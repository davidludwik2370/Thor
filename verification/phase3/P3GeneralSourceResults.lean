import P3GeneralSourceAssignment

namespace Production.Standard.General.Source.Raw.Body
open PartC (Callee Site)
open ThorFrontParse (Tree)
open Control Equations Resolved.Core
set_option autoImplicit false

def resultSlots (c : Context) := c.head.outputs.filterMap fun r =>
  r.binder.map fun (_,p) => ((p,c.head.key.2),r.type)

-- All-named value packs share the local slot machinery. A promoted
-- owned result pack requires the separate post-cleanup reload rule.
def initializeResults (c : Context) (t : Tree) (body : Piece c) : Option (Piece c) := do
  let slots := resultSlots c
  if slots.isEmpty then return body
  guard (slots.length == c.head.outputs.length)
  let fields ← fieldsOf c slots
  let blank ← fields.mapM (fun (_,rep) => rep.zero)
  let values ← node c t (.inheritOdin .representation) [] (fun _ => Control.values blank)
    false false c.outputs (.zero (slots.map Prod.snd))
  -- A saved exact return carries a mathematical value. Its private
  -- result header must give up its backing before the slot retires.
  let numbers := slots.filterMap fun (k,ty) => if (numberKind ty).isSome then some k.1 else none
  openScope ⟨site c.unit t,.inheritOdin .declaration,slots,[values],true,List.replicate slots.length false,numbers,none,[]⟩ body

-- The destination here is always the header's result slot, even when
-- a different local with the same spelling is visible at the return.
def returnAt (c : Context) (env : Lexical) (t : Tree) : Option (Piece c) := do
  guard (!env.deferred)
  let slots := resultSlots c
  if slots.isEmpty then return ← result c env t
  let p := site c.unit t
  let lhs ← slots.mapM fun (k,ty) => location c t k ty
  let raw ← group t "values"
  if raw.isEmpty then
    node c t (.inheritOdin .branch) lhs (fun ts =>
      bare p (.bind (Control.ordered ts) fun dst =>
        Control.ordered ((slots.zip dst).map fun ((_,ty),x) => Slot.read p ty x))) true
      (actions := .exit p (lhs.map Piece.actions))
  else
    let rhs ← outputs c env raw c.outputs
    let tail := raw.map ThorFrontParse.Tree.span == [t.span]
    guard (!tail || c.head.pureFn)
    let rule := if tail then Source.Rule.extension "fn-tail" else .inheritOdin .branch
    node c t rule (lhs ++ rhs) (fun ts =>
      .bind (Control.ordered (ts.take lhs.length)) fun dst =>
        saveResults p (commit (Slot.write p) dst) (ts.drop lhs.length)) true
      (actions := .exit p (rhs.map Piece.actions))

end Production.Standard.General.Source.Raw.Body
