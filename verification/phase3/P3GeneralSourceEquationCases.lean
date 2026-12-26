import P3GeneralSourceEquations
import P3GeneralMixedRuleCases
import P3GeneralNameRuleCases

namespace Production.Standard.General.Source.Equations.Tests
open PartC Control Control.Cases Source.Cases Wiring.Tests Requests.Tests Mixed.Tests
set_option autoImplicit false
set_option maxRecDepth 12000

-- A constant condition has already been resolved. The remaining arms
-- emit and return their own instantiation's value. No use of pieces.
def source (last : Option W) : Rule W
  | .inherited .operation,o,[],[(.native "int",.value)],[] =>
    if o.instances = (literal 4).instances then some (mark 4)
    else if o.instances = (literal 5).instances then last.map mark else none
  | .extension "expr-ternary",_,[[(.native "int",.value)],[(.native "int",.value)]],
      [(.native "int",.value)],[yes,no] =>
    some (branch (fun vs => vs == [1]) (values [1]) yes no)
  | _,_,_,_,_ => none

theorem formedExample {active}
    (parent : FileRules.atSite active form.atSource = some .thor)
    (child : FileRules.atSite active (literal 4).atSource = some .thor) :
    Specified active build (source (some 5)) (pieces true) selection body := by
  refine ⟨retained parent child,?_⟩
  intro o d path found
  have member : o = form ∨ o = literal 4 ∨ o = literal 5 := by
    cases path with
    | here => exact .inl rfl
    | child mem sub =>
      rcases List.mem_cons.mp mem with rfl|tail
      · cases sub with
        | here => exact .inr (.inl rfl)
        | child mem _ => cases mem
      · obtain rfl := List.mem_singleton.mp tail
        cases sub with
        | here => exact .inr (.inr rfl)
        | child mem _ => cases mem
  rcases member with rfl|rfl|rfl
  · change some (Mixed.Local.mk [scalar,scalar] scalar decision) = some d at found
    cases found
    intro xs len
    change xs.length = 2 at len
    cases xs with
    | nil => simp at len
    | cons a rest =>
      cases rest with
      | nil => simp at len
      | cons b tail =>
        have h : tail.length = 0 := Nat.succ.inj (Nat.succ.inj len)
        obtain rfl := List.length_eq_zero_iff.mp h
        rfl
  · change some (Mixed.Local.mk [] scalar (leaf 4)) = some d at found
    cases found
    intro xs len
    obtain rfl := List.length_eq_zero_iff.mp len
    rfl
  · change some (Mixed.Local.mk [] scalar (leaf 5)) = some d at found
    cases found
    intro xs len
    obtain rfl := List.length_eq_zero_iff.mp len
    rfl

theorem unselected {active} :
    meaning build (source none) selection = none ∧
    ¬Specified active build (source (some 4)) (pieces true) selection body := by
  refine ⟨?_,fun h => ?_⟩
  · rw [meaning,ite_eq_left selectedPaths]
    simp only [Wiring.Tests.selection,Wiring.Tests.input,component,List.mapM_cons,List.mapM_nil,List.map_cons,List.map_nil,Wiring.output,↓reduceIte]
    rfl
  have bad := h.2 (literal 5) ⟨[],scalar,leaf 5⟩ cold rfl [] rfl
  change some (mark 4) = some (mark 5) at bad
  cases bad

-- Even if the rule could infer a corrected input list, a conflicting
-- operand partition on the original form cannot be silently repaired.
theorem wrongPartition :
    meaning build (source (some 5))
      (.atUse form [scalar ++ scalar] scalar [input 4,input 5]) = none := by
  rw [meaning]
  split
  · rw [component]
    simp [Wiring.output,Wiring.Tests.input]
  · rfl

-- Check against the local operator even when both arms return the
-- same value. The choices differ in effect order under substitution.
theorem noEager :
    ¬agrees build (source (some 5)) form [scalar,scalar] scalar
      {decision with operation := fun xs => Control.ordered xs} := by
  intro h
  have bad := h [mark 4,mark 4] rfl
  cases bad

-- Two scalar projections of an already evaluated pair can come from
-- one implicit expansion. Their spans, substitutions, result types and
-- native aspects coincide. The parent's indices distinguish the fields.
def implicitAt (pos : List Nat) : Occurrence := {literal 4 with position := pos}

def expanded (p q : List Nat) : Wiring.Form :=
  .atUse {form with rule := .extension "eval-order"} [scalar,scalar] (scalar ++ scalar)
    [.atUse (implicitAt p) [] scalar [],.atUse (implicitAt q) [] scalar []]

def projections (row : List W) : Rule W
  | .inherited .operation,o,[],[(.native "int",.value)],[] => do
      let [i] := o.position | none
      return values [← row[i]?]
  | .extension "eval-order",_,[_,_],_,[x,y] => some (Control.ordered [x,y])
  | _,_,_,_,_ => none

theorem sharedSpan (left right : W) :
    (implicitAt [0]).atSource = (implicitAt [1]).atSource ∧
    (implicitAt [0]).instances = (implicitAt [1]).instances ∧
    meaning build (projections [left,right]) (expanded [0] [1]) =
      some (Control.ordered [values [left],values [right]]) ∧
    meaning build (projections [left,right]) (expanded [0] [0]) = none ∧
    meaning build (projections [left,right]) (expanded [1] [0]) = none ∧
    meaning build (projections [left,right]) (expanded [0] [0,1]) = none ∧
    meaning build (projections [left,right]) (.atUse (implicitAt [1]) [] scalar []) = none := by
  simp [meaning,Mixed.positioned,Mixed.position,Mixed.branches,expanded,implicitAt,literal,form,List.range_succ,component,Wiring.output]
  rfl

theorem distinctPositions (p q : List Nat) (ok : Mixed.positioned (expanded p q) = true) :
    p = [0] ∧ q = [1] := by
  rw [Mixed.positioned,Bool.and_eq_true] at ok
  have sub := ok.2
  unfold expanded at sub
  exact ⟨(Mixed.child sub 0 (by simp)).1,(Mixed.child sub 1 (by simp)).1⟩

open NameRules.Tests

def bindings (o : Occurrence) : Option NameRules.Cell :=
  if o = atName then some cell else none

theorem location :
    agrees build (storage bindings live) atName [] (NameRules.Tests.result false) right ∧
    ¬agrees build (storage bindings live) atName [] (NameRules.Tests.result false) (NameRules.access cell 88) ∧
    ¬agrees build (storage bindings live) atName [] (NameRules.Tests.result true) right ∧
    ¬agrees build (storage bindings live) {atName with instances := []} [] (NameRules.Tests.result false) right ∧
    ¬agrees build (storage bindings live) atName [] [(.native "bool",.place true false)] right ∧
    ¬agrees build (storage bindings []) atName [] (NameRules.Tests.result false) right := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro xs len
    obtain rfl := List.length_eq_zero_iff.mp len
    simp [Mixed.route,atName,bindings,storage,NameRules.Tests.result,guard]
    rfl
  all_goals
    intro bad
    have impossible := bad [] rfl
    simp [Mixed.route,atName,bindings,storage,NameRules.Tests.result,guard,cell] at impossible <;>
      cases impossible

end Production.Standard.General.Source.Equations.Tests
