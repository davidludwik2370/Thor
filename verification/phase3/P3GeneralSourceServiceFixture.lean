import P3GeneralSourceFormatCases
import P3GeneralSourceServices

namespace Production.Standard.General.Source.Raw.Tests
open PartC RequestTests Process Request Sequence.Fold
set_option autoImplicit false

-- A call inside a real procedure with the specified package installed.
-- Each control selects its own reader and runtime continuation.
def serviceCall (src imports cmd : String) (l : Service.Library) (actual : String) :
    Option (Body.Context × Lexical × ThorFrontParse.Tree) := do
  let x := FormatCases.sample "" imports cmd src
  let base := Physical.effective x
  let w : ThorShipReads.World := fun
    | .binding dir => if dir == "/src/runtime/" ++ l.key then some (.resolved actual) else base (.binding dir)
    | q => base q
  let i ← ThorShipReads.run w (Origins.prepare host (Origins.request x))
  let j := Requests.key (Reviewed.canonical i)
  let img ← config host j
  let fs ← parse {img with disk := j.entries} j.entries
  let s ← Service.client w (Packages.context host j) fs [l]
  let a := Question.answers (← Question.solve s)
  let p ← lookup (some s) "/p/main.thor" "sample" none a
  let d ← declared s a p
  let h ← Types.signature s a p
  let (_,body) ← d.routine
  let frame ← procedureFrame d.unit d.value
  let params := h.inputs.map (fun f => ((f.binder,h.key.2),f.param.type))
  let env := {outermost s a with frames := [frame],types := params,definitions := formals s a p params}
  let c : Body.Context := ⟨s,a,j.command,d.unit,h⟩
  let b ← Raw.block c.unit h.key.2 body
  let sel ← Local.passes s a c.unit env h.key.2 b
  guard (b.order.length == 1)
  let (stmt,scope) ← cursor b sel.collecting sel.checking 0
  guard (Catalog.visible scope).isSome
  let bs := push s a c.unit b env scope
  if (header stmt).kind == "ExpressionStatement" then return (c,bs,← child stmt "expr")
  let [expr] ← group stmt "values" | none
  return (c,bs,expr)

-- Test only. Project a finished expression through administrative
-- steps. An observable instruction or exhausted budget gives no answer.
def probeArguments (p : Control.Project Resolved.Core.Item)
    (t : Control.Term Resolved.Core.Item) : Option (List Resolved.Core.Item) := do
  let mut state : Control.State Resolved.Core.Item := ⟨t,[],1⟩
  for _ in [:80] do
    if let ⟨.finish (.normal xs),[],_⟩ := state then return xs
    let .advance none none next := Control.step p.table p.encode state 0 | none
    state := next
  none


end Production.Standard.General.Source.Raw.Tests
