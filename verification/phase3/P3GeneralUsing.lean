import P3GeneralNames
import P3GeneralTree

namespace Production.Standard.General.Names.Using
open PartC Resolved
set_option autoImplicit false

-- The native member layout at the actual specialization. A step is one
-- direct selection, including implicit indirection of that receiver.
-- The projection is a field/bit-field identity or a small-array ordinal.
structure Step where
  owner : Callee
  member : Site ⊕ Nat
  indirect : Bool
  deriving DecidableEq

-- Include all direct members. Descend only through a using field into
-- the native promoted layout. "_" contributes no binding of its own.
inductive Member where
  | field (name : String) (atField : Step) (promoted : List Member)

abbrev Path := List Step
abbrev Target := Callee × Path
abbrev Frame := List (String × Target)

def paths (route : Path) : List Member → List (String × Path)
  | [] => []
  | .field x part nested :: more =>
    let next := route ++ [part]
    (if x == "_" then [] else [(x,next)]) ++ paths next nested ++ paths route more

-- Check the *whole* new frame, before looking up a particular use.
-- A prior local has path []. Outer scopes do not participate here.
def insert (locals : Frame) (receiver : Target) (fields : List Member) : Option Frame :=
  let all := locals ++ (paths receiver.2 fields).map fun (x,p) => (x,(receiver.1,p))
  if (all.map Prod.fst).Nodup then some all else none

theorem collisionFree {locals base fields frame}
    (accepted : insert locals base fields = some frame) : (frame.map Prod.fst).Nodup := by
  dsimp only [insert] at accepted
  split at accepted
  · cases accepted
    assumption
  · contradiction

variable {α op : Type}

-- Use the ordinary direct field operation of the receiver type. Do
-- not evaluate and save a promoted address at the using declaration.
def select (site : Site) (field : Step → op) (receiver : Tree α op) : Path → Tree α op
  | [] => receiver
  | k :: ks => select site field (.primitive site (field k) [receiver]) ks

def reference (site : Site) (field : Step → op) (scope : Lexical Target) (name : String) :
    Option (Tree α op) :=
  (nearest scope name).map fun (key,p) => select site field (.name key) p

theorem compose (site : Site) (field : Step → op) (base : Tree α op) (p q : Path) :
    select site field base (p ++ q) = select site field (select site field base p) q := by
  induction p generalizing base with
  | nil => rfl
  | cons _ _ ih => exact ih _

-- A single receiver subterm, followed by one ordinary selector per
-- step, in this use's environment. Each bind propagates nonlocal exits.
theorem current (o : Operations α op) (env : Env α) (site : Site) (field : Step → op)
    (scope : Lexical Target) (name : String) (k : Callee) (p : Path)
    (bound : nearest scope name = some (k,p)) :
    (reference site field scope name).map (eval o env) =
      some (p.foldl (fun prev step =>
        Control.Term.bind (Control.ordered [prev]) (o.prim site (field step)))
        (eval o env (.name k))) := by
  simp only [reference,bound,Option.map_some,Option.some.injEq]
  clear bound
  generalize Tree.name k = root
  induction p generalizing root with
  | nil => rfl
  | cons a p ih =>
    rw [select,ih,List.foldl_cons]
    simp only [eval,children]

end Production.Standard.General.Names.Using
