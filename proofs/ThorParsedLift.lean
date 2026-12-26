import ThorParsedRegion

/- A default callback literal has its own lexical body and activation.
   Its specialization shares only the static parent substitutions. -/
namespace ThorParsedLift
open ThorParsedGraph (Entry)
open ThorFrontCatalog (Body World)
open ThorFrontCallable (Lift)
open ThorFrontApply (Key)
set_option maxRecDepth 11000
set_option maxHeartbeats 2600000

def template (b : Body) (lit : Lift) : Body :=
  let owner := {b.owner with site := lit.handler.site,name := "",payload := lit.keyword::lit.body}
  let ps := (lit.params.zip lit.handler.inputs).map fun (x,t) =>
    (x.pos,ThorFrontArguments.Field.mk (ThorFrontRead.str x) t .required)
  ⟨owner,lit.handler.site,ps,[],[],[],[],none,lit.handler.outputs,[],none,lit.body⟩

def lifts (w : World) (e : Entry) : Option (List Entry) := do
  let b ← w.bodies.find? (·.start == e.1.proc)
  b.captures.mapM fun lit => do
    let tr ← ThorFrontBodies.readDefault ⟨w,b,e.1⟩ lit
    let k : Key := ⟨lit.handler.site,e.1.env⟩
    ThorParsedGraph.bind w.catalog (k,tr)

def extend (w : World) (es : List Entry) : Option (World × List Entry) := do
  let bs := w.bodies.flatMap fun b => b.captures.map (template b)
  let lifted ← es.mapM (lifts w)
  return ({w with bodies := w.bodies ++ bs},es ++ lifted.flatten)

theorem keeps {w es world entries}
    (h : extend w es = some (world,entries)) :
    world.catalog = w.catalog ∧ es <+: entries ∧ w.bodies <+: world.bodies ∧
      ∃ ls, es.mapM (lifts w) = some ls ∧ entries = es ++ ls.flatten := by
  obtain ⟨ls,added,v⟩ := Option.bind_eq_some_iff.mp h
  cases v
  exact ⟨rfl,⟨_,rfl⟩,⟨_,rfl⟩,ls,added,rfl⟩
end ThorParsedLift
