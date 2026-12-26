import P3GeneralOverlap
import P3GeneralFunctionCases

namespace Production.Standard.General.Source.Cases
open PartC Control Control.Cases
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

def literal (i : Nat) : Occurrence :=
  ⟨site 1,.thor,.inheritOdin .operation,[Functions.Cases.instanceKey i],[i - 4]⟩
def form : Occurrence := ⟨site 2,.thor,.extension "expr-ternary",[],[]⟩
def num := Ground.native "int"
def leaf (v : W) : Fragment W := ⟨separate [] [num],fun _ => mark v⟩
def decision : Fragment W :=
  ⟨separate [num,num] [num],fun xs => match xs with
    | [yes,no] => branch (fun vs => vs == [1]) (values [1]) yes no
    | _ => skip⟩
def body : Node W := .apply form decision
  [.apply (literal 4) (leaf 4) [],.apply (literal 5) (leaf 5) []]

def rules (other : Option (Fragment W)) : Rules W :=
  ⟨false,fun x => if x = literal 4 then some (leaf 4) else other,fun _ => some decision⟩

theorem sameSpelling : (literal 4).atSource = (literal 5).atSource ∧
    lookup (rules (some (leaf 5))) (literal 4) = some (leaf 4) ∧
    lookup (rules (some (leaf 5))) (literal 5) = some (leaf 5) ∧
    ok (evaluate body) [4] (.returned [Pilot.encode 4]) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  simp only [body,evaluate,List.map_cons,List.map_nil]
  decide +kernel

theorem accepted : Ready (rules (some (leaf 5))) body [num] := by
  constructor
  · apply Checked.node ⟨rfl,decision,rfl,fun _ _ => Iff.rfl,fun _ => rfl⟩
    intro child mem
    rcases List.mem_cons.mp mem with rfl|next
    · exact .node ⟨rfl,leaf 4,rfl,fun _ _ => Iff.rfl,fun _ => rfl⟩ (by simp)
    · obtain rfl := List.mem_singleton.mp next
      exact .node ⟨rfl,leaf 5,rfl,fun _ _ => Iff.rfl,fun _ => rfl⟩ (by simp)
  · exact .formed (.cons (.formed .nil (show separate [] [num] [] [num] from ⟨rfl,rfl⟩))
      (.cons (.formed .nil (show separate [] [num] [] [num] from ⟨rfl,rfl⟩)) .nil))
      (show separate [num,num] [num] [[num],[num]] [num] from ⟨rfl,rfl⟩)

theorem invalidTags (f : Fragment W) (args) :
    let permissive := fun _ : Occurrence => some f
    let wrongId := {form with rule := Rule.extension "expr-ternry"}
    let wrongFile := {form with source := Dialect.Source.odin}
    expected false permissive permissive (.apply wrongId f args) = none ∧
    ¬Checked false permissive permissive (.apply wrongId f args) ∧
    expected false permissive permissive (.apply wrongFile f args) = none ∧
    ¬Checked false permissive permissive (.apply wrongFile f args) := by
  intro permissive wrongId wrongFile
  have first := invalidRole (site := wrongId) (by decide +kernel) false permissive permissive f args
  exact ⟨first.1, first.2, invalidRole (site := wrongFile) rfl false permissive permissive f args⟩

theorem cold : Uses (literal 5) body :=
  .child (List.mem_cons_of_mem _ List.mem_cons_self) .here

theorem missing (ts) : ¬Ready (rules none) body ts := by
  intro h
  obtain ⟨_,found⟩ := everySite (s := rules none) h.1 cold
  have impossible : none = some _ := found
  contradiction

-- No runtime observation of this example distinguishes the absent arm.
-- Nevertheless, changing the second binding cannot reuse the source rule.
theorem retarget : ¬overlap (rules (some (leaf 5))) (rules (some (leaf 4))) body := by
  intro compatible
  obtain ⟨a,b,h,g,same⟩ := compatible _ cold
  have ha : leaf 5 = a := Option.some.inj h
  have hb : leaf 4 = b := Option.some.inj g
  subst a b
  have equal := congrArg (fun v => ok v [5] (.returned [Pilot.encode 5])) (same.2 [])
  exact (by decide +kernel : ok (mark 5) [5] (.returned [Pilot.encode 5]) ≠
    ok (mark 4) [5] (.returned [Pilot.encode 5])) equal

end Production.Standard.General.Source.Cases
