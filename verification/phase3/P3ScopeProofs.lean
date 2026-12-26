import P3OwnerProofs

namespace Production.Standard.Calls.Owners
open PartC
set_option autoImplicit false

-- Each deferred release resolves the *current* slot. Even under an
-- arbitrary tail of earlier registrations the saved result cannot
-- be replaced by a value read during unwinding.
theorem releaseFrame {s z : Ledger} {use slot : Site} (ok : s.release use slot = some z) :
    z.stack = s.stack ∧ z.cells = s.cells ∧ z.pending = s.pending := by
  unfold Ledger.release at ok
  split at ok
  · cases ok
    exact ⟨rfl,rfl,rfl⟩
  split at ok
  · obtain ⟨c,_,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp rest
    cases last
    exact ⟨rfl,rfl,rfl⟩
  · contradiction

theorem emptyBinding {s : Ledger} {use slot : Site}
    (known : s.cells.lookup slot = some .emptyText) :
    s.release use slot = some s := by
  simp [Ledger.release,known]

theorem drainFrame {s z : Ledger} {outer}
    (ok : s.drain outer = some z) :
    z.stack = s.stack ∧ z.cells = s.cells ∧ z.pending = outer := by
  have fold : ∀ (xs : List (Site × Site)) (a : Ledger),
      xs.foldlM (fun acc item => acc.release item.1 item.2) a = some z →
      z.stack = a.stack ∧ z.cells = a.cells ∧ z.pending = a.pending := by
    intro xs
    induction xs with
    | nil => intro a h; simp at h; subst z; exact ⟨rfl,rfl,rfl⟩
    | cons x xs ih =>
      intro a h
      obtain ⟨b,first,rest⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨s₁,c₁,p₁⟩ := releaseFrame first
      obtain ⟨s₂,c₂,p₂⟩ := ih b rest
      exact ⟨s₂.trans s₁,c₂.trans c₁,p₂.trans p₁⟩
  unfold Ledger.drain at ok
  dsimp only [guard] at ok
  split at ok
  · exact fold _ {s with pending := outer} ok
  · contradiction

theorem registered (t : Table) (h : Header) (s : Ledger) (use slot : Site) (p : Site)
    (assigned : s.cells.lookup slot = some (.whole p)) :
    simple t h s (.free use slot true) =
      some {s with pending := (use,slot)::s.pending} := by
  simp [simple,assigned]

theorem lastBinding {s : Ledger} {use slot p} {c : Claim}
    (newest : s.cells.lookup slot = some (.whole p))
    (held : s.find p = some c) (live : c.released = none) :
    ({s with pending := (use,slot)::s.pending} : Ledger).drain s.pending =
      some (s.change {c with released := some use}) := by
  simp [Ledger.drain,guard,List.foldlM,Ledger.release,newest,held,live]

-- A source leave is stronger than a direct call of Ledger.exit. All
-- registered statements must actually have run before the transfer.
theorem transferAtReturn {s z : Ledger} {p : Site} {t h site}
    (captured : s.stack = [.whole p])
    (leave : simple t h s (.leave site) = some z) (ok : z.issue = none) :
    ∃ final, s.drain [] = some final ∧ final.pending = [] ∧
      (∃ c, final.find p = some c ∧ c.released = none) ∧
      ∀ c ∈ final.claims, c.name.isSome → c.released = none → c.origin = p := by
  obtain ⟨_,_,drain⟩ := Option.bind_eq_some_iff.mp leave
  obtain ⟨final,clean,exit⟩ := Option.bind_eq_some_iff.mp drain
  obtain ⟨values,_,empty⟩ := drainFrame clean
  exact ⟨final,clean,empty,successfulOwner (values.trans captured) exit ok⟩

def Preserves (a b : Ledger) : Prop :=
  b.stack = a.stack ∧ b.pending = a.pending ∧ b.claims = a.claims ∧
  ∀ slot k, a.cells.lookup slot = some k → b.cells.lookup slot = some k

theorem preservesStable {a b : Ledger} (ok : stable a b) : Preserves a b := by
  simp only [stable,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨_,stack⟩,pending⟩,claims⟩,names⟩ := ok
  refine ⟨stack,pending,claims,?_⟩
  intro slot k read
  have present : ∀ xs : List (Site × Kind), xs.lookup slot = some k → (slot,k) ∈ xs := by
    intro xs
    induction xs with
    | nil => simp
    | cons pair tail ih =>
      obtain ⟨x,y⟩ := pair
      by_cases same : slot = x
      · subst x
        simp at *
        grind
      · intro has
        apply List.mem_cons_of_mem
        apply ih
        simpa [List.lookup,beq_eq_false_iff_ne.mpr same] using has
  exact (names (slot,k) (present _ read)).trans read

-- A back edge can only carry a normal path. Closed paths are exported
-- as returns, never as a new loop head. No execution length is fixed.
inductive Back : Ledger → Ledger → Prop
  | nil (s) : Back s s
  | next {s mid last paths} (prefixSteps : Back s mid) (checked : repeatable mid paths)
      (path : last ∈ paths) (openPath : last.closed = false) : Back s last

theorem anyIterations {a b : Ledger} (trace : Back a b) : Preserves a b := by
  induction trace with
  | nil => exact ⟨rfl,rfl,rfl,fun _ _ hit => hit⟩
  | next _ checked path running ih =>
    obtain ⟨stack,pending,claims,names⟩ := ih
    simp only [repeatable,Bool.and_eq_true,List.all_eq_true] at checked
    have stableNow := (checked.2 _ path).2
    simp only [running,Bool.false_or] at stableNow
    obtain ⟨st,pend,cl,ns⟩ := preservesStable stableNow
    exact ⟨st.trans stack,pend.trans pending,cl.trans claims,
      fun slot k prior => ns slot k (names slot k prior)⟩

end Production.Standard.Calls.Owners
