import P3GeneralAdmission

namespace Production.Standard.General.Source.Sequence.Fold.Incoming.Ports
open PartC (Site)
open Application.Callable
set_option autoImplicit false

-- The contract describes every slice in the specialized signature.
-- Use relative field paths at the value, then attach the binder once.
abbrev Leaf := String × Contracts.Shape

def qualify (name path : String) :=
  if path.isEmpty then name else name ++ "." ++ path

mutual
inductive Leaves (types : Layouts) : Ground → List Leaf → Prop where
  | scalar {name} : Leaves types (.native name) []
  | callback {fn cc args rs} : Leaves types (.callable fn cc args rs) []
  | named {k t xs} : types k = some t → Leaves types t xs → Leaves types (.declared k) xs
  | fixed {n t} : Leaves types t [] → Leaves types (.fixed n t) []
  | flat {t} : Leaves types t [] → Leaves types (.slice t) [("",.flat)]
  | rows {t} : Leaves types t [("",.flat)] → Leaves types (.slice t) [("",.rows)]
  | slot {t} : Leaves types t [("",.flat)] → Leaves types (.pointer false t) [("",.emptySlot)]
  | list {t} : ListTarget types t → Leaves types (.pointer false t) [("",.list)]
  | record {fs xs} : Fields types fs xs → Leaves types (.aggregate "struct" fs) xs

inductive ListTarget (types : Layouts) : Ground → Prop where
  | dynamic {t} : Leaves types t [("",.flat)] → ListTarget types (.dynamic t)
  | fixed {n t} : Leaves types t [("",.flat)] → ListTarget types (bounded n t)
  | named {k t} : types k = some t → ListTarget types t → ListTarget types (.declared k)

inductive Fields (types : Layouts) : List (String × Ground) → List Leaf → Prop where
  | nil : Fields types [] []
  | cons {field t rest xs ys} : Leaves types t xs → Fields types rest ys →
      Fields types ((field,t)::rest) (xs.map (fun x => (qualify field x.1,x.2)) ++ ys)
end

structure Port where
  name : String
  binder : Site
  type : Ground

def input (f : Linking.Formal Ground) : Port := ⟨f.name,f.binder,f.param.type⟩

def output (origin : Site) (r : General.Result Ground) : Port :=
  let (name,binder) := r.binder.getD ("",origin)
  ⟨name,binder,r.type⟩

-- A single direct slice result is implicit, even if named. Record
-- fields and components of a result tuple require their full names.
def component (single : Bool) (p : Port) (x : Leaf) : Contracts.Component :=
  ⟨if single && x.1.isEmpty then "" else qualify p.name x.1,p.binder,x.2⟩

inductive Cover (types : Layouts) (single : Bool) : List Port → List Contracts.Component → Prop where
  | nil : Cover types single [] []
  | cons {p rest xs ys} : Leaves types p.type xs →
      (∀ x ∈ xs, (single = true ∧ x.1 = "") ∨ (p.name ≠ "" ∧ p.name ≠ "_")) →
      Cover types single rest ys →
      Cover types single (p::rest) (xs.map (component single p) ++ ys)

def flag (h : Header) :=
  match h.outputs with
  | [⟨.native "bool",some (name,_)⟩] =>
    if name == "_" || name.isEmpty then none else some name
  | _ => none

def Matches (types : Layouts) (h : Header) (api : Contracts.Interface) : Prop :=
  h.pureFn = false ∧ api.flag = flag h ∧
    Cover types false (h.inputs.map input) api.inputs ∧
    Cover types (h.outputs.length == 1) (h.outputs.map (output h.key.1)) api.outputs

theorem guarded {types h api name} (ok : Matches types h api) (test : api.flag = some name) :
    ∃ atName, h.outputs = [⟨.native "bool",some (name,atName)⟩] ∧ name ≠ "_" := by
  rw [ok.2.1] at test
  unfold flag at test
  split at test
  · rename_i n p eq
    split at test
    · contradiction
    · rename_i valid
      cases test
      exact ⟨p,eq,fun bad => by simp [bad] at valid⟩
  · contradiction

end Production.Standard.General.Source.Sequence.Fold.Incoming.Ports
