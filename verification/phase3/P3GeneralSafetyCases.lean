import P3GeneralSafety
import P3GeneralLifetimeCases
import P3GeneralPolicyCases

namespace Production.Standard.General.Safety.Cases
open PartC Control Control.Cases Agreement.Cases
set_option autoImplicit false

theorem scalar :
    published start start [] [Pilot.encode 1] [Pilot.encode 1] ∧
    ¬published start start [] [Pilot.encode 1] [Pilot.encode 2] ∧
    ¬published start start [] [Pilot.encode 1] [] ∧
    ¬published start start [] [Pilot.encode 1] [{Pilot.encode 1 with ty := "float"}] := by
  refine ⟨⟨fun _ _ => False,fun _ _ h => h.elim,by simp,.cons ⟨rfl,rfl,.nil⟩ .nil⟩,?_,?_,?_⟩
  all_goals intro bad; exact (by decide +kernel : ¬_) (equalBits bad)

def wrong := claim start 7 5 (Pilot.encode 99)
theorem nestedChange :
    ¬published pair.2 wrong.2 [owner] [] [] := by
  intro ok
  obtain ⟨x,y,left,right,_,eq⟩ := nested ok (List.mem_singleton_self owner)
  have old : Pilot.encode 4 = x := Option.some.inj left
  have new : Pilot.encode 99 = y := Option.some.inj right
  rw [← old,← new] at eq
  exact (by decide +kernel : (Pilot.encode 4).bits ≠ (Pilot.encode 99).bits) eq

def pointer (n : Nat) : Value := ⟨"view",[],[(0,{pair.1.base with offset := n})]⟩

theorem shifted :
    ¬published pair.2 pair.2 [] [pointer 1] [pointer 2] := by
  rintro ⟨rel,imagesOK,_,vs⟩
  cases vs with
  | cons h _ =>
    cases h.2.2 with
    | cons edge _ =>
      have shift : 1 = (2 : Nat) := (imagesOK _ _ edge.2).1
      contradiction

theorem noRoot {h p a} : ¬ At h [] p a := by
  intro inside
  induction inside with
  | root get _ => simp at get
  | child _ _ _ ih => exact ih

theorem accounting :
    ¬Inventory pair.2 [] ⟨pair.2,[owner],[]⟩ ∧
    ¬Inventory pair.2 [pointer 0] ⟨pair.2,[],[pointer 0]⟩ ∧
    ¬Inventory pair.2 [pointer 0,pointer 0] ⟨pair.2,[owner],[pointer 0,pointer 0]⟩ := by
  have edge : At pair.2 [pointer 0] [0,0] pair.1.base := .root rfl rfl
  have a : At pair.2 [pointer 0,pointer 0] [0,0] pair.1.base := .root rfl rfl
  have b : At pair.2 [pointer 0,pointer 0] [1,0] pair.1.base := .root rfl rfl
  refine ⟨?_,?_,?_⟩
  · intro inv
    obtain ⟨_,inside,_⟩ := inv.used owner (List.mem_singleton_self owner)
    exact noRoot inside
  · intro inv
    obtain ⟨_,inside,_⟩ := inv.source _ _ edge
    contradiction
  · intro inv
    have impossible := inv.unique _ _ _ _ a b rfl
    contradiction

def wrap : Source.Fragment W :=
  ⟨fun _ _ => True,fun cs => .ensure (Control.ordered cs) (fun _ => emit 9)⟩
def inherited : Source.Occurrence := ⟨site 1,.odin,.inheritOdin .lifetime,[],[]⟩
def ext : Source.Occurrence := ⟨site 3,.thor,.extension "expr-ternary",[],[]⟩
def effect : Source.Fragment W := ⟨fun _ _ => True,fun _ => mark 7⟩
def bad : Source.Fragment W := ⟨fun _ _ => True,fun _ => mark 8⟩
def program : Source.Node W := .apply inherited wrap [.apply ext effect []]
def nativeOnly : Source.Occurrence → Option (Source.Fragment W) := fun _ => some wrap
def extended : Source.Occurrence → Option (Source.Fragment W) := fun _ => some effect

theorem mixed :
    Source.Checked false nativeOnly extended program ∧
    ok (Source.evaluate program) [7,9] (.returned [Pilot.encode 7]) ∧
    ¬Source.Checked false nativeOnly (fun _ => none) program ∧
    ¬Source.Checked false nativeOnly extended (.apply ext bad []) := by
  refine ⟨?_,by simp only [program,Source.evaluate,List.map_cons,List.map_nil]; decide +kernel,?_,?_⟩
  · apply Source.Checked.node ⟨rfl,wrap,rfl,fun _ _ => Iff.rfl,fun _ => rfl⟩
    intro child inside
    obtain rfl := List.mem_singleton.mp inside
    exact .node ⟨rfl,effect,rfl,fun _ _ => Iff.rfl,fun _ => rfl⟩ (by simp)
  · rintro ⟨_,children⟩
    exact Source.noFallback (site := ext) rfl rfl (children _ List.mem_cons_self)
  · rintro ⟨⟨_,expected,hit,same⟩,_⟩
    have chosen : effect = expected := Option.some.inj hit
    rw [← chosen] at same
    have diff := same.2 []
    have observed := congrArg (fun t => ok t [7] (.returned [Pilot.encode 7])) diff
    exact (by decide +kernel : ok (effect.operation []) [7] (.returned [Pilot.encode 7]) ≠
      ok (bad.operation []) [7] (.returned [Pilot.encode 7])) observed

end Production.Standard.General.Safety.Cases
