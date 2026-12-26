import FlowPack

namespace Practical.Exits.Checks
open PartC Production Production.Standard.General Production.Standard.General.Control
open Production.Standard.General.Spec Production.Standard.General.Spec.Calculus
set_option autoImplicit false

def site (n : Nat) : Site := ("return.thor",n,n+1)
def label := site 1
def other := site 2
def scalar : Linking.Head Ground :=
  ⟨(site 0,[]),true,"odin",[],[⟨.native "int",some ("v",site 4)⟩]⟩
def mixed : Linking.Head Ground :=
  {scalar with outputs := scalar.outputs ++ [⟨.slice (.native "int"),none⟩]}

theorem conventions (n : Native) :
    ¬promotes n scalar [] ∧ promotes n scalar [0] ∧ ¬promotes n scalar [1] ∧
    promotes n mixed [] ∧ ¬promotes n {mixed with pureFn := false} [] ∧
    ¬promotes n {mixed with convention := "c"} [] := by
  have scalarOnly : ¬Backed n (.native "int") := by
    intro h
    cases h with | atom h => simp at h
  simp [promotes,scalar,mixed,scalarOnly]
  exact Backed.slice

theorem layout (n : Native) :
    Backed n (.fixed 4 (.aggregate "struct" [("a",.native "string")])) ∧
    ¬Backed n (.aggregate "struct" [("_", .slice (.native "u8"))]) ∧
    ¬Backed n (.pointer false (.slice (.native "u8"))) := by
  refine ⟨.fixed (.field (f := ("a",.native "string")) (by simp) (by simp)
    (.atom (by simp))), ?_, fun h => by cases h⟩
  intro h
  generalize hg : ("struct" : String) = tag at h
  cases h with
  | soa => contradiction
  | field mem keep _ => simp at mem; subst_vars; simp at keep

theorem escapes :
    consume other (.leave label label : Exit Nat) = .leave label label ∧
    consume label (.leave label label : Exit Nat) = .normal [] ∧
    consume label (.again label label : Exit Nat) ≠ .normal [] ∧
    consume label (.ret label [1]) = .ret label [1] := by decide

def reg (n : Nat) : Registration Nat := held n n (fun x _ => values [x])

theorem order (p : Control.Project Nat) (h : Heap) :
    let ds := [reg 2,reg 5]
    let r := Exit.leave (α := Nat) other label
    Drain p r ds.reverse h 0 [(5,[]),(2,[])] h 0 ∧
    ¬Drain p r ds.reverse h 0 [(2,[]),(5,[])] h 0 := by
  refine ⟨.step (finish _ _ _) (.step (finish _ _ _) (.empty _ _)),?_⟩
  intro back
  have wrong := (reverse_once (finish _ h 0) back).1
  contradiction

theorem selected (p : Control.Project Nat) (h : Heap) :
    let arm : Arm Nat := ⟨some (values [1]), .finish (.leave other label)⟩
    let rows : List (Arm Nat) := [⟨none,skip⟩,arm]
    Runs p (labelled other (search other (fun _ => true) rows skip)) h 0 []
      (.leave other label) h 0 := by
  intro arm rows
  have path : Scan p other (fun _ => true) rows skip h 0 []
      (Control.chain other [arm]) h 0 := .save (.hit (finish _ _ _) rfl)
  have work := chain_exit (a := arm) (p := p) other [] (finish _ h 0) (by simp)
  exact label_step other (search_path path work)

theorem saved (p : Control.Project Value) (m : Machine) (env : Env)
    (h : Heap) (v : Value) :
    let header := {scalar with outputs := [⟨.native "int",none⟩]}
    Runs p (returnPack m header env [v]) h 1 [] (.normal [v]) h 1 :=
  packed (.saved rfl (.empty _ _))

end Practical.Exits.Checks
