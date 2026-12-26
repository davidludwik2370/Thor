import P3GeneralRowReplay

/- Reconstruct the named obligations at the same heap transitions.
   Binding a transferred owner in the destination adds a name, not a
   new allocation. A later release of that allocation pays both names.
   Relocation carries them to the newly issued generation. -/
namespace Production.Standard.General.History.Origins
open PartC (Site)
open Contracts.Rows.Caller
set_option autoImplicit false

abbrev Names := List (Site × Window)
abbrev Log := List (Row × Names)

-- Require the newly published object and its actual owner, rather
-- than accepting any still-live value that happens to have a name.
def issued (r : Row) : Option Window := do
  let (ref,v) :: _ := r.after.shared.objects | none
  let ticket ← r.after.shared.owners.lookup ref
  let w : Window := ⟨ref,v.bits.length,true,some ticket⟩
  guard (r.after.next == r.before.next+1 && ref.generation == r.before.next &&
    Flow.endable r.after w)
  return w

theorem issuedOwner {r w} (made : issued r = some w) :
    r.after.next = r.before.next+1 ∧ w.base.generation = r.before.next ∧
    w.owns r.after.shared := by
  unfold issued at made
  split at made <;> try contradiction
  obtain ⟨t,_,more⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨_,ok,more⟩ := Option.bind_eq_some_iff.mp more
  cases more
  simp [guard,failure] at ok
  exact ⟨ok.1,ok.2.1,(Flow.endableIff.mp ok.2.2).1⟩

def allocation (p : Site) (object : Nat) : Op → Option Site
  | .create atSite key .. | .grow atSite key .. =>
    if atSite = p ∧ object = key.2.1 then some key else none
  | .populate atSite key .. =>
    if atSite = p ∧ object = atSite.2.1 then some key else none
  | _ => none

def destination (p : Site) (src : Slot) : Op → Option Site
  | .move atSite key dst _ =>
    if atSite = p ∧ localAt key = src then some dst else none
  | _ => none

def unique (code : List Op) (f : Op → Option Site) : Option Site := do
  let [key] := (code.filterMap f).eraseDups | none
  return key

-- A plain visit cannot introduce an obligation. A transfer binds
-- the successor ticket at the actual destination declaration.
def bindings (code : List Op) (r : Row) : Option Names := do
  match r.op with
  | none =>
    if r.after.next = r.before.next then return []
    let w ← issued r
    let p ← r.site
    let key ← unique code (allocation p w.base.object)
    return [(key,w)]
  | some (.transfer w) =>
    let [a] := r.routes | none
    let p ← r.site
    let t ← w.owner
    let key ← unique code (destination p a.localSlot)
    guard (a.allocation == w && Flow.endable r.after (Flow.successor w t))
    return [(key,Flow.successor w t)]
  | _ => return []

-- Require a live, caller-releasable owner for every name in this
-- profile. Neither a stale view nor an unobserved obligation qualifies.
def permittedName (entry : Heap) (r : Row) (b : Site × Window) : Bool :=
  decide (entry.next ≤ b.2.base.generation) && Flow.endable r.after b.2

theorem presentName {entry r b} (ok : permittedName entry r b) :
    b.2.base.generation ≥ entry.next ∧ b.2.present r.after.shared := by
  simp [permittedName,Flow.endableIff] at ok
  obtain ⟨_,h⟩ := ok
  obtain ⟨v,found,len⟩ := h.1.2.2.2
  have same : Production.origin b.2.base = b.2.base := by
    simp [Production.origin,← h.1.1]
  exact ⟨by assumption,v,by rw [same,found],by simp [h.1.1,len]⟩

def update (before : Pure.Ledger) (r : Row) : Option Pure.Ledger := do
  match r.op with
  | some (.release w) => return Pure.step before (.release w)
  | some (.relocate w) => return Pure.step before (.grow w (← issued r))
  | _ => return before

def record (entry : Heap) (code : List Op) (r : Row) (before : Pure.Ledger) :
    Option (Names × Pure.Ledger) := do
  let names ← bindings code r
  guard (names.all (permittedName entry r))
  let updated ← update before r
  return (names,names.foldl (fun xs (key,w) => Pure.step xs (.bind key w)) updated)

theorem recorded {entry code r before names after}
    (done : record entry code r before = some (names,after)) :
    bindings code r = some names ∧ Pure.changes entry r names before after := by
  unfold record at done
  obtain ⟨xs,placed,rest⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨_,ok,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨next,action,rest⟩ := Option.bind_eq_some_iff.mp rest
  cases rest
  have paid : names.all (permittedName entry r) := by simpa [guard,failure] using ok
  refine ⟨placed,fun b mem => presentName (List.all_eq_true.mp paid b mem),next,?_,rfl⟩
  unfold update at action
  split at action
  · cases action; simp_all
  · obtain ⟨w,found,action⟩ := Option.bind_eq_some_iff.mp action
    cases action
    have fact := (issuedOwner found).2
    simp_all
    exact ⟨w,fact.1,fact.2,rfl⟩
  · split <;> simp_all

def account (entry : Heap) (code : List Op) :
    Pure.Ledger → List Row → Option (Log × Pure.Ledger)
  | debts, [] => some ([],debts)
  | debts, r::rs => do
    let (names,next) ← record entry code r debts
    let (events,last) ← account entry code next rs
    return ((r,names)::events,last)

theorem accounted {entry code debts rows events last}
    (done : account entry code debts rows = some (events,last)) :
    events.map Prod.fst = rows ∧ Pure.Tracked entry debts events last ∧
    ∀ x ∈ events, bindings code x.1 = some x.2 := by
  induction rows generalizing debts events with
  | nil =>
    cases done
    exact ⟨rfl,.done _,by simp⟩
  | cons r tail ih =>
    rw [account] at done
    obtain ⟨⟨names,next⟩,changed,rest⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨⟨xs,final⟩,checked,rest⟩ := Option.bind_eq_some_iff.mp rest
    cases rest
    obtain ⟨kept,valid,bound⟩ := ih checked
    obtain ⟨named,step⟩ := recorded changed
    refine ⟨by simp [kept],.more step valid,?_⟩
    intro x mem
    rcases List.mem_cons.mp mem with rfl | member
    · exact named
    · exact bound x member

-- A certificate for a complete, ordinarily returning entry point
-- cannot appeal to an implicit scratch sweep or a returned owner.
def discharged (code : List Op) (rows : List Row) : Option Log := do
  let (events,[]) ← account ⟨Literal.initial,1⟩ code [] rows | none
  return events

theorem noDebt {code rows events} (hit : discharged code rows = some events) :
    events.map Prod.fst = rows ∧ Pure.Tracked ⟨Literal.initial,1⟩ [] events [] ∧
    ∀ x ∈ events, bindings code x.1 = some x.2 := by
  unfold discharged at hit
  obtain ⟨pair,done,rest⟩ := Option.bind_eq_some_iff.mp hit
  split at rest <;> try contradiction
  cases rest
  subst_vars
  exact accounted done

end Production.Standard.General.History.Origins
