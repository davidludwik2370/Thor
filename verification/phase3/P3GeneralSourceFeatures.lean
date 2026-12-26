import P3GeneralSourceRouting

namespace Production.Standard.General.Source.Raw.Features
open Sequence.Fold
open ThorFrontParse (Tree)
set_option autoImplicit false

-- Each line enables its positive terms minus its own negative terms.
-- The file combines those sets by union. Even a negative mention of
-- using-stmt suppresses Thor's automatic enablement for that file.
structure Policy where
  mentioned : Bool := false
  statements : Bool := false
  context : Bool := false
  deriving BEq

def line (p : Policy) (raw : List Nat) : Option Policy := do
  let tag := ThorInput.word "#+feature "
  if !tag.isPrefixOf raw then return p
  let rest := raw.drop tag.length
  let text := rest.takeWhile (· != 47)
  guard (text.length == rest.length || (ThorInput.word "//").isPrefixOf (rest.drop text.length))
  let words := ((text.map fun k => if ThorPackage.tagSpace k then 32 else k).splitOn 32).filter
    (fun w => !w.isEmpty)
  -- Do not infer any behavior for unknown controls or controls that
  -- change the meaning of arithmetic in this interpretation.
  guard (words.all fun w =>
    ["using-stmt","global-context","dynamic-literals","force-type-assert"].any fun name =>
      w == ThorInput.word name || w == ThorInput.word ("!" ++ name))
  let has := fun name => words.contains (ThorInput.word name)
  let yes := fun name => has name && !has ("!" ++ name)
  return ⟨p.mentioned || has "using-stmt" || has "!using-stmt",
    p.statements || yes "using-stmt",p.context || yes "global-context"⟩

def policy (u : Frontend.Unit) := u.tags.lines.foldlM line {}

def Policy.allows (p : Policy) (thor : Bool) :=
  p.statements || (thor && !p.mentioned)

theorem explicit {p : Policy} (set : p.mentioned) (thor : Bool) :
    p.allows thor = p.statements := by simp [Policy.allows,set]

theorem automatic {p : Policy} (absent : p.mentioned = false) :
    p.allows true = true ∧ p.allows false = p.statements := by simp [Policy.allows,absent]

def enabled (u : Frontend.Unit) :=
  (policy u).any (·.allows (ThorFrontParse.thorMode u.file.name false))

-- The parameter list of a procedure type also occurs in aliases,
-- nested signatures and anonymous procedures. An embedded field is
-- never such a parameter. No identifier or string search is involved.
def occurrence (t : Tree) : Option Tree := do
  match (header t).kind with
  | "Using" => return t
  | "ProcedureType" =>
    (children (← child t "params")).find? fun f => (details f).promoted
  | _ => none

end Production.Standard.General.Source.Raw.Features
