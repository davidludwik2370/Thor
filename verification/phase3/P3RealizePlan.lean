import P3PlanGraph
import P3ProcessJob
import P3RuntimeSteps
import P3SourceRoute
import P3DriverImports

/- Construct the source classifier's second interpretation. Reuse the
   one independently selected semantics, never the lowerer's observation
   or the backend exit status. The packet checks for local writes and
   missing imports still take precedence. -/
namespace Production.Standard.Flow.Realize
open PartC
open ThorShipReads (World run)
set_option autoImplicit false

abbrev Pages := List ThorFrontDiscovery.Entry

noncomputable def compile (pages : Pages) : Plan → Host.Plan
  | .reject c cs => .refuse c cs
  | .accept r => .ready (runtime r)
  | .ask query rest => .ask query fun v => compile pages (rest (some v))
  | .graph root edges rest =>
    awaitWalk (fun q => compile pages (rest (some q))) (graph pages root edges)
  | .demand mode site proc rest =>
    .compute mode site (Host.Replay.job proc site) fun vs final =>
      compile pages (rest vs final)

-- Check only reached requests. A diverging or failed demand must not
-- require the continuation to admit an answer. A finite read must have
-- a real response. The implementation uses no proof of this condition.
def Covered (pages : Pages) (w : World) : Plan → Prop
  | .reject .. => True
  | .accept r => Exact r
  | .ask query rest => ∃ v, w query = some v ∧ Covered pages w (rest (some v))
  | .graph root edges rest =>
    ∃ q, run w (graph pages root edges) = some q ∧ Covered pages w (rest (some q))
  | .demand mode _ proc rest =>
    ∀ endAt vs, proc.result = some endAt → Host.answer mode endAt.reason = some vs →
      Covered pages w (rest vs endAt.final)

theorem classified {pages w f} (proof : Covered pages w f) (prior) :
    Bridge.Agrees (resolve w prior f) (run w (Host.schedule prior (compile pages f))) := by
  induction f generalizing prior with
  | reject => exact ⟨rfl,rfl⟩
  | accept => exact matchesRuntime proof prior
  | ask query rest ih =>
    obtain ⟨v,got,next⟩ := proof
    simp only [resolve,compile,Host.schedule,run,got,Option.bind_some]
    exact ih _ next _
  | graph root edges rest ih =>
    obtain ⟨q,got,next⟩ := proof
    rw [resolve,compile,faithful got,waited got]
    exact ih _ next _
  | demand mode site proc rest ih =>
    rw [resolve,compile,Host.schedule,Host.Replay.sameResult]
    cases finished : proc.result with
    | none => trivial
    | some z =>
      simp only
      cases done : Host.answer mode z.reason with
      | none => exact ⟨rfl,rfl⟩
      | some vs => exact ih _ _ (proof _ _ finished done) _

-- For the scalar fast path the reference gives one explicit answer per
-- eligible context. The corresponding program enters with the supplied
-- memory and returns its result directly, with no host work.
def scalarEntry (f : ThorScalar.File) (i : Context) : Option EntryPoint := do
  let .finite [] (.returned values) state ← Reference.expected f i | none
  return ⟨⟨state,0⟩,.finish (.normal values)⟩

def scalar (f : ThorScalar.File) : Host.Runtime where
  abi := (Reference.scalar f).publicNames
  procedures := fun _ => none
  enter := scalarEntry f
  requiredChoices := (Reference.scalar f).must

noncomputable def plan (more : Source) (p : Platform) (i : Origins.Prepared) (pages : Pages) :=
  match Reference.readFile p (Reviewed.canonical i) with
  | some file => Host.Plan.ready (scalar file)
  | none => compile pages (Bridge.selected more p i)

-- Report only a mandatory rejection available during loading. A failed
-- task, a valid plan or a job requiring execution cannot supply one.
def early : Host.Plan → ThorShipReads.Task Locals.Failure
  | .ask q next => .ask q fun v => early (next v)
  | .refuse c cs => .done (some (c,cs))
  | .unsupported | .ready _ | .compute .. => .fail

noncomputable def rules (more : Source) : Locals.Rules where
  failure p i problem := early (plan more p i (match problem with
    | .options => []
    | .incomplete q => q.sources))
  plan p i sheets := plan more p i (sheets.map Locals.Sheet.file)

theorem selected {p i sheets more} (clean : Locals.errors sheets = [])
    (other : Reference.readFile p (Reviewed.canonical i) = none) :
    (Load.Bound.withImports (rules more)).start p i sheets =
      compile (sheets.map Locals.Sheet.file) (Bridge.selected more p i) := by
  simp [Locals.Rules.start,clean,Load.Bound.withImports,rules,plan,other]

theorem fromSource {more p i sheets w} (clean : Locals.errors sheets = [])
    (other : Reference.readFile p (Reviewed.canonical i) = none)
    (ok : Covered (sheets.map Locals.Sheet.file) w (Bridge.selected more p i)) :
    Bridge.Agrees (Reviewed.decideSource more p w (Reviewed.canonical i))
      (run w (Host.schedule [] ((Load.Bound.withImports (rules more)).start p i sheets))) := by
  rw [selected clean other,Reviewed.decideSource,other]
  exact classified ok []

end Production.Standard.Flow.Realize
