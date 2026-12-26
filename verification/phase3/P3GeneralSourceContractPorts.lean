import P3GeneralSourceWritten

/- An executable constructor for direct components of the general interface.
   Every successful result must cover the actual signature. An unhandled
   parameter type cannot disappear from the list of obligations. -/
namespace Production.Standard.General.Source.Raw.Check.Written
open PartC (Site)
open Sequence.Fold Incoming.Ports
set_option autoImplicit false

-- A transfer destination is a pointer to an owner slot or to a row
-- list. It is never interchangeable with an input row or the table.
def direct : Ground → Option (List Leaf)
  | .native _ => some []
  | .slice (.native _) => some [("",.flat)]
  | .slice (.slice (.native _)) => some [("",.rows)]
  | .pointer false (.slice (.native _)) => some [("",.emptySlot)]
  | .pointer false (.dynamic (.slice (.native _))) => some [("",.list)]
  | .pointer false (.aggregate "fixed-capacity"
      [("len",.native "int"),("storage",.fixed _ (.slice (.native _)))]) => some [("",.list)]
  | _ => none

theorem directLeaves {t xs} (found : direct t = some xs) (types : Layouts) :
    Leaves types t xs := by
  unfold direct at found
  split at found
  · cases found; exact .scalar
  · cases found; exact .flat .scalar
  · cases found; exact .rows (.flat .scalar)
  · cases found; exact .slot (.flat .scalar)
  · cases found; exact .list (.dynamic (.flat .scalar))
  · cases found; exact .list (.fixed (.flat .scalar))
  · contradiction

def fields (single : Bool) : List Port → Option (List Contracts.Component)
  | [] => some []
  | p::ps => do
    let xs ← direct p.type
    guard (xs.all fun x => (single && x.1 == "") || (p.name != "" && p.name != "_"))
    return xs.map (component single p) ++ (← fields single ps)

theorem covered {one ps xs} (found : fields one ps = some xs) (types : Layouts) :
    Cover types one ps xs := by
  induction ps generalizing xs with
  | nil => cases found; exact .nil
  | cons p ps ih =>
    simp only [fields,Bind.bind,Option.bind_eq_some_iff,Option.pure_def] at found
    obtain ⟨here,leaf,_,names,ys,more,eq⟩ := found
    cases eq
    refine .cons (directLeaves leaf types) ?_ (ih more)
    intro x member
    have all : here.all (fun x => (one && x.1 == "") || (p.name != "" && p.name != "_")) :=
      by
        unfold guard at names
        split at names <;> first | assumption | contradiction
    simpa using List.all_eq_true.mp all x member

def signature (h : Linking.Head Ground) : Option Contracts.Interface := do
  guard (!h.pureFn)
  let ins ← fields false (h.inputs.map input)
  let outs ← fields (h.outputs.length == 1) (h.outputs.map (Incoming.Ports.output h.key.1))
  return ⟨ins,outs,flag h⟩

theorem matchesPorts {h i} (made : signature h = some i) (types : Layouts) :
    Matches types h i := by
  simp only [signature,Bind.bind,Option.bind_eq_some_iff,Option.pure_def] at made
  obtain ⟨_,kind,_,ins,_,outs,eq⟩ := made
  cases eq
  exact ⟨by simpa [guard] using kind,rfl,covered ins types,covered outs types⟩

def resolveAt {s c} (m : Member s c) (h : Linking.Head Ground) :
    Option (Option Contracts.Summary) := do
  let some cs ← declaredAt m | return none
  let i ← signature h
  return some (← Contracts.resolve i cs)

theorem formed {s c} (a : Catalog.Answers) {m : Member s c} {r : Body.Routine s c}
    (mem : r ∈ allRows [m]) (same : r.proc.head.key.1 = m.key) {summary}
    (made : resolveAt m r.proc.head = some (some summary)) :
    ∃ i cs, Formed a m r i cs summary := by
  simp only [resolveAt,Bind.bind,Option.bind_eq_some_iff,Option.pure_def] at made
  obtain ⟨(_|cs),source,ok⟩ := made
  · cases ok
  simp only [Option.bind_eq_some_iff] at ok
  obtain ⟨i,sig,_,solved,eq⟩ := ok
  cases eq
  exact ⟨i,cs,mem,same,source,matchesPorts sig _,solved⟩

end Production.Standard.General.Source.Raw.Check.Written
