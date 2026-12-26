import ThorParsedPublication

/- Compare finite binding decisions, never closures or runtime results.
   Assemble on the two sides independently, including every selected
   specialization, even if the entry used in the test never calls it. -/
namespace ThorParsedRecipe
open ThorParsedLink (Session link proc activate)
open ThorParsedGraph (Entry)
open ThorParsedBlueprint (Seed expand)
open ThorParsedRegion (assemble)
open ThorParsedInvocation (entry)
open ThorParsedTypes (key)
open ThorTyped (Key)
open ThorInvokePlan (Call)
open ThorInvokeProgram (Program Procedure)
open ThorHelperProgram (Op)
set_option synthInstance.maxSize 2000
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

abbrev Row := Key × Seed
abbrev Plan := List Row × Call

def row (s : Session) (e : Entry) : Option Row := do
  return (key s.entries e.1,← ThorParsedLink.select s e)

def plan (s : Session) (root name : String) : Option Plan := do
  return (← s.entries.mapM (row s),← entry s root name)

def build (r : Row) : Option (Key × Procedure Op) := do
  return (r.1,← assemble (expand r.2))

def program (p : Plan) : Option (Program Op × Call) := do
  return (← p.1.mapM build,p.2)

def linked (s : Session) (root name : String) : Option (Program Op × Call) := do
  return (← link s,← entry s root name)

theorem each (s e) : row s e >>= build = proc s e := by
  simp only [row,proc,activate,bind,Option.bind]
  cases ThorParsedLink.select s e <;> rfl

theorem every (s es) :
    (List.mapM (row s) es >>= List.mapM build) = es.mapM (proc s) := by
  induction es with
  | nil => rfl
  | cons a es ih =>
    rw [List.mapM_cons,List.mapM_cons,← each,← ih]
    cases row s a with
    | none => rfl
    | some x =>
      cases es.mapM (row s) <;> cases h : build x <;>
        simp [List.mapM_cons,bind,Option.bind] <;> simp [h]

theorem assembly (s root name) : (plan s root name >>= program) = linked s root name := by
  unfold plan linked link
  rw [← every]
  cases s.entries.mapM (row s) with
  | none => rfl
  | some rs =>
    cases entry s root name <;> cases h : rs.mapM build <;>
      simp [program,bind,Option.bind] <;> simp [h]

theorem keys {s root name p} (ok : plan s root name = some p) :
    p.1.map Prod.fst = s.entries.map (key s.entries ∘ Prod.fst) ∧ entry s root name = some p.2 := by
  simp only [plan,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨rs,h,c,t,v⟩ := ok
  cases v
  refine ⟨?_,t⟩
  suffices ∀ es vs, List.mapM (row s) es = some vs →
      vs.map Prod.fst = es.map (key s.entries ∘ Prod.fst) from this _ _ h
  intro es
  induction es with
  | nil => simp
  | cons a es ih =>
    intro vs got
    simp only [List.mapM_cons,row,bind,Option.bind_eq_some_iff] at got
    obtain ⟨_,⟨x,_,f⟩,tail,d,r⟩ := got
    cases r
    cases f
    exact congrArg (List.cons _) (ih _ d)
end ThorParsedRecipe
