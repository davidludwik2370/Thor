import P3GeneralOrigin

namespace Production.Standard.General.Safety
open PartC History Lifetime
set_option autoImplicit false

-- Observable logical payloads, including their embedded references.
-- Allow different publication sites to receive independent copies.
-- Follow every reference pair in the same relation, even for cycles.
inductive Pairs {α : Type} (r : α → α → Prop) : List α → List α → Prop where
  | nil : Pairs r [] []
  | cons {x y xs ys} : r x y → Pairs r xs ys → Pairs r (x::xs) (y::ys)

def payload (rel : Ref → Ref → Prop) (x y : Value) :=
  x.ty = y.ty ∧ x.bits = y.bits ∧
    Pairs (fun (a b : Nat × Ref) => a.1 = b.1 ∧ rel a.2 b.2) x.references y.references

def images (before after : Heap) (rel : Ref → Ref → Prop) :=
  ∀ a b, rel a b → a.offset = b.offset ∧
    ∃ x y, before.shared.objects.lookup (Production.origin a) = some x ∧
      after.shared.objects.lookup (Production.origin b) = some y ∧ payload rel x y

def published (before after : Heap) (ds : List Pure.Delivery) (source target : List Value) :=
  ∃ rel, images before after rel ∧
    (∀ d ∈ ds, rel d.original.base d.published.base) ∧
    Pairs (payload rel) source target

theorem equalBits {h k ds xs ys} (ok : published h k ds xs ys) :
    xs.map (fun v => (v.ty,v.bits)) = ys.map (fun v => (v.ty,v.bits)) := by
  obtain ⟨rel,_,_,each⟩ := ok
  induction each with
  | nil => rfl
  | cons pair _ ih => simp [pair.1,pair.2.1,ih]

theorem nested {h k ds xs ys} (ok : published h k ds xs ys) {d} (mem : d ∈ ds) :
    ∃ x y, h.shared.objects.lookup (Production.origin d.original.base) = some x ∧
      k.shared.objects.lookup (Production.origin d.published.base) = some y ∧
      x.ty = y.ty ∧ x.bits = y.bits := by
  obtain ⟨rel,holds,linked,_⟩ := ok
  obtain ⟨_,x,y,hx,hy,same⟩ := holds _ _ (linked _ mem)
  exact ⟨x,y,hx,hy,same.1,same.2.1⟩

-- The source labels each transition where a named owner is bound.
-- The trace is a consequence of the run, never an independent summary.
abbrev BindingEvent := List (Site × Window)
abbrev Trace := List (Row × BindingEvent)
structure Labels (m : Flow.Machine) where
  paths : Resolve m
  binds : Flow.Config m → Flow.Move m → BindingEvent

variable {m : Flow.Machine} {l : Labels m}
inductive Recorded (l : Labels m) : Flow.Config m → Trace → Flow.Config m → Prop where
  | nil (q) : Recorded l q [] q
  | cons {q e xs t} (atStep : Flow.Tried m q e)
      (legalStep : ∀ a, e.access = some a → Vetting.legal q.1 a)
      (tail : Recorded l e.after xs t) :
      Recorded l q ((row l.paths q e,l.binds q e)::xs) t

theorem segment {q xs t} (ran : Recorded l q xs t) :
    Segment l.paths q (xs.map Prod.fst) t := by
  induction ran with
  | nil => exact .done _
  | cons tried legalStep _ ih => exact .more tried legalStep ih

-- Neither no normal exit nor success of a single path can stand in
-- for safety. Demand physical and logical permission on *prefixes*.
def Proper (l : Labels m) (start : Flow.Config m → Prop) :=
  Vetting.Safe (Flow.fromStarts m start) ∧
    ∀ q xs t, start q → Recorded l q xs t → ∀ e, Flow.Tried m t e → current (row l.paths t e)

theorem attempted {start} (ok : Proper l start) {q xs t} (beginning : start q)
    (ran : Recorded l q xs t) {e} (tryNext : Flow.Tried m t e) :
    (∀ op, e.access = some op → Vetting.legal t.1 op) ∧
    (∀ a ∈ l.paths t e, a.current t.1) :=
  ⟨fun _ used => checkedAttempt (segment ran) beginning ok.1 tryNext used,
    (ok.2 _ _ _ beginning ran _ tryNext).2⟩

theorem noStale {start} (ok : Proper l start) {q xs t} (beginning : start q)
    (ran : Recorded l q xs t) {e} (tryNext : Flow.Tried m t e)
    {a h ticket} (via : a ∈ l.paths t e) (issued : a.epoch = some ticket)
    (moved : t.1 = Flow.reissue h (Production.origin a.allocation.base) ticket) : False := by
  have live := (attempted ok beginning ran tryNext).2 a via
  rw [moved] at live
  exact expired rfl issued _ live

structure Return where
  caller : Heap
  owners : List Pure.Delivery
  results : List Value

-- Paths enumerate logical result components requiring backing. An inline
-- value and an empty value without backing have no edge. Include the
-- result number and the index of each reference in its typed payload.
inductive At (h : Heap) (vs : List Value) : List Nat → Ref → Prop where
  | root {i v j off r} : vs[i]? = some v → v.references[j]? = some (off,r) →
      At h vs [i,j] r
  | child {p parent v j off r} : At h vs p parent →
      h.shared.objects.lookup (Production.origin parent) = some v →
      v.references[j]? = some (off,r) → At h vs (j::p) r

-- A bisimulation checks bytes and field offsets, but does not by itself
-- require the ledger to describe precisely these results. Require a
-- bijection between *occurrences* and the caller-owned deliveries. A
-- single internal owner can still be copied to two distinct results.
structure Inventory (last : Heap) (vs : List Value) (out : Return) : Prop where
  source : ∀ p a, At last vs p a → ∃ d ∈ out.owners,
    d.original.base = a ∧ At out.caller out.results p d.published.base
  target : ∀ p b, At out.caller out.results p b → ∃ d ∈ out.owners,
    d.published.base = b ∧ At last vs p d.original.base
  used : ∀ d ∈ out.owners, ∃ p, At last vs p d.original.base ∧
    At out.caller out.results p d.published.base
  unique : ∀ p q a b, At out.caller out.results p a → At out.caller out.results q b →
    Production.origin a = Production.origin b → p = q

def correct (l : Labels m) (entry last : Flow.Config m) (history : Trace)
    (source : List Value) (out : Return) :=
  Pure.Normal l.paths entry last history out.caller out.owners ∧
    published last.1 out.caller out.owners source out.results ∧ Inventory last.1 source out

theorem fresh {entry last xs vs out} (ok : correct l entry last xs vs out)
    {p a} (actual : At last.1 vs p a) :
    entry.1.next ≤ a.generation ∧ ∃ b, At out.caller out.results p b ∧
      entry.1.next ≤ b.generation := by
  obtain ⟨d,mem,rfl,reach⟩ := ok.2.2.source p a actual
  obtain ⟨_,_,_,_,valid⟩ := ok.1
  exact ⟨(valid.inside d mem).1,_,reach,(valid.outside d mem).1⟩

theorem debtReturned {entry last xs vs out} (ok : correct l entry last xs vs out) :
    ∃ ledger, Pure.Tracked entry.1 [] xs ledger ∧ ∀ d ∈ ledger,
    ∃ p a, At last.1 vs p a ∧ Production.origin a = d.generation := by
  obtain ⟨_,_,other,run,valid⟩ := ok.1
  refine ⟨other,run,?_⟩
  intro d mem
  obtain ⟨v,inList,id⟩ := valid.named d mem
  obtain ⟨delivery,used,rfl⟩ := List.mem_map.mp inList
  obtain ⟨p,reach,_⟩ := ok.2.2.used delivery used
  exact ⟨p,_,reach,id⟩

-- The machine describes one activation through its last user defer,
-- before promotion. The result of the stop is read directly there.
-- Each normal exit requires a legal publication, and the relation on
-- actual outputs forbids *any* invalid one. Traps have no output duty.
def Checked (l : Labels m) (start : Flow.Config m → Prop)
    (publishes : Flow.Config m → List Value → Return → Prop) :=
  Proper l start ∧
    ∀ q xs t, start q → Recorded l q xs t → ∀ choice vs,
      Flow.perform m t.1 (m.next t.2 choice) = .inl (.returned vs) →
      (∃ output, publishes t vs output) ∧
      ∀ out, publishes t vs out → correct l q t xs vs out

theorem allReturns {start pub} (ok : Checked l start pub) {q xs t} (entry : start q)
    (ran : Recorded l q xs t) {choice vs}
    (normal : Flow.perform m t.1 (m.next t.2 choice) = .inl (.returned vs)) :
    ∃ out, pub t vs out ∧ correct l q t xs vs out := by
  obtain ⟨⟨out,has⟩,every⟩ := ok.2 _ _ _ entry ran _ _ normal
  exact ⟨out,has,every out has⟩

theorem noMissing {start pub} (ok : Checked l start pub) {q xs t} (entry : start q)
    (ran : Recorded l q xs t) {choice vs}
    (normal : Flow.perform m t.1 (m.next t.2 choice) = .inl (.returned vs))
    (absent : ∀ out, ¬pub t vs out) : False := by
  obtain ⟨out,has,_⟩ := allReturns ok entry ran normal
  exact absent out has

end Production.Standard.General.Safety
