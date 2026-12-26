import RustStaticTypes

namespace Independent.RustStatic
open Cargo (Files)
open Cargo.Inputs (Env)
open CrateInputs (Request Switch)
set_option autoImplicit false

-- A dependency identifies inputs, never an interface or a typecheck
-- result. Artifact provenance, target compatibility and exact active
-- settings have to be established separately before using this rule.
structure Origin where
  name : String
  artifact : String
  root : String
  cfg : Names
  deriving Repr, BEq

abbrev Catalog := List Origin

def library (files : Files) (origins : Catalog) (link : String × String) :
    Option (List Module) := do
  let name := link.1
  let file := link.2
  guard (ident name)
  let [lib] := origins.filter (fun o => o.artifact == file) | none
  guard (lib.name == name && Cargo.rustFile lib.root)
  let units ← RustItems.graph files lib.root
  units.mapM fun u => do
    let m ← items lib.cfg u
    return {m with path := name :: m.path}

def nonLibrary : Switch → Bool
  | .library .. => false
  | _ => true

-- A source-only link with closed leaves. A top-level module shadowing
-- an external crate would occupy the same logical key. Decline that
-- layout rather than bind the wrong source. Nested shadowing is legal.
def linked (origins : Catalog) (files : Files) (root : String) (flags : Words)
    (env : Env) : Option Result := do
  if let some result := derive files root flags env then return result
  let job ← CrateInputs.decode flags
  let links := CrateInputs.externs job.options
  guard (!links.isEmpty && ident job.name && BuildOps.validEnv env && Cargo.rustFile root)
  let cfg ← features (job.options.filter nonLibrary)
  let ms ← (← RustItems.graph files root).mapM (items cfg)
  let names := links.map Prod.fst
  guard (!ms.any (fun m => m.path.head?.any names.contains))
  let leaves ← links.mapM (library files origins)
  return check names (ms ++ leaves.flatten)

-- Reuse a result only if the queried declarations have the same source
-- bindings. An unrelated artifact can be added, removed or reordered.
def agrees (xs ys : Catalog) (flags : Words) : Prop :=
  ∀ j, CrateInputs.decode flags = some j →
    ∀ link ∈ CrateInputs.externs j.options,
      xs.filter (·.artifact == link.2) = ys.filter (·.artifact == link.2)

theorem stable (xs ys : Catalog) (files : Files) (root : String) (flags : Words)
    (env : Env) (same : agrees xs ys flags) :
    linked xs files root flags env = linked ys files root flags env := by
  have aux (j : CrateInputs.Job) (h : CrateInputs.decode flags = some j)
      (ls : List (String × String)) (subset : ∀ x ∈ ls, x ∈ CrateInputs.externs j.options) :
      ls.mapM (library files xs) = ls.mapM (library files ys) := by
    induction ls with
    | nil => rfl
    | cons x l ih =>
      have one : library files xs x = library files ys x := by
        simp only [library]
        rw [same j h x (subset x (by simp))]
      simp only [List.mapM_cons,one,ih (fun y hy => subset y (by simp [hy]))]
  unfold linked
  cases d : derive files root flags env with
  | some => rfl
  | none =>
    cases h : CrateInputs.decode flags with
    | none => rfl
    | some j =>
      simp only [Option.bind_eq_bind,Option.bind_some]
      simp only [aux j h _ (fun x hx => hx)]

theorem plain (catalog : Catalog) (files : Files) (root : String) (flags : Words)
    (env : Env) (r : Result) (h : derive files root flags env = some r) :
    linked catalog files root flags env = some r := by
  simp [linked,h]

end Independent.RustStatic
