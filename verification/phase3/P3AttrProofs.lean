import P3Allocation
import P3EditProofs

namespace Production.Standard.Attributes
open PartC Calls
set_option autoImplicit false

-- A read in either runtime arm counts, even under a literal guard.
-- A compiler-created cleanup is not a second use of a named owner.
theorem bothArms (ps : Policies) (p : Site) (yes no : List Step) (o : Occurrence) :
    o ∈ localStep ps (.branch p yes no) ↔
    o ∈ localUses ps yes ∨ o ∈ localUses ps no := by
  simp [localStep]

theorem synthetic (ps : Policies) (slot : Site) :
    localStep ps (.free slot slot true) = [] := by
  simp [localStep,occurrence]

theorem differentSlot (a : Policy) (p inner outer : Site) (other : inner ≠ outer) :
    localStep [(outer,a)] (.read p inner) = [] := by
  have different : (inner == outer) = false := by simpa using other
  simp [localStep,occurrence,List.lookup,different]

theorem neverHidden (ps : Policies) (p : Site) (c : Cause) :
    quiet ps (.confirmed p) = false ∧ quiet ps (.mandatory c) = false := ⟨rfl,rfl⟩

theorem unacknowledged (ps : Policies) (roots : List Site) (cleanup : Bool) (p : Site)
    (hit : p ∈ roots)
    (openRoot : muted ps p (if cleanup then .leakUnknown else .lifetimeUnknown) = false) :
    quiet ps (.uncertain roots cleanup) = false := by
  apply Bool.eq_false_iff.mpr
  intro silenced
  have all := (Bool.and_eq_true_iff.mp silenced).2
  have quietRoot := List.all_eq_true.mp all p hit
  exact Bool.noConfusion (openRoot.symm.trans quietRoot)

-- The induction is on paths of arbitrary length, independent of the
-- algorithm's number of rounds. In particular this includes back edges.
inductive Reaches (g : Graph) (root : Job) : Job → Prop where
  | here : Reaches g root root
  | step {key dst es p} : Reaches g root key → g.lookup key = some es →
      Effect.enter p dst ∈ es → Reaches g root dst

theorem recorded {seen : PathsTo} {key : Job} (ok : (seen.lookup key).isSome) :
    ∃ path, (key,path) ∈ seen := by
  obtain ⟨path,h⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨left,right,eq,_⟩ := List.lookup_eq_some_iff.mp h
  exact ⟨path,by simp [eq]⟩

theorem covered {g : Graph} {seen : PathsTo} {root key : Job}
    (start : (seen.lookup root).isSome)
    (done : closed g seen) (reached : Reaches g root key) :
    ∃ path, (key,path) ∈ seen := by
  induction reached with
  | here => exact recorded start
  | @step name dst es p _ found edge ih =>
    obtain ⟨path,hit⟩ := ih
    have out := List.all_eq_true.mp done (name,path) hit
    simp only [found,Option.any_some,List.all_eq_true] at out
    exact recorded (out (.enter p dst) edge)

theorem noOperation {g : Graph} {root key : Job} {loc : Site}
    (ok : examine g root loc = some none) (reached : Reaches g root key) :
    ∃ es, g.lookup key = some es ∧ ∀ p, Effect.operation p ∉ es := by
  let seen := closure g g.length [(root,[])]
  have accepted : (seen.lookup root).isSome = true ∧ closed g seen = true ∧
      firstIssue g seen loc = none := by
    simp only [examine,guard] at ok
    split at ok
    · rename_i test
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp test
      exact ⟨a,b,Option.some.inj ok⟩
    · contradiction
  obtain ⟨path,hit⟩ := covered accepted.1 accepted.2.1 reached
  obtain ⟨es,found,_⟩ := (Option.any_eq_true ..).mp (List.all_eq_true.mp accepted.2.1 (key,path) hit)
  refine ⟨es,found,?_⟩
  intro p active
  have congruent := List.findSome?_eq_none_iff.mp accepted.2.2 (key,path) hit
  have clear := Option.bind_eq_none_iff.mp congruent es found
  have bad := List.findSome?_eq_none_iff.mp clear (.operation p) active
  contradiction

-- Tie the reachable edges back to the actual typed bodies. A graph
-- assembled from an unrelated package is not a witness for this claim.
def Faithful (fs : Calls.Package) (g : Graph) :=
  ∀ job es, (job,es) ∈ g → summarize fs job = some es

theorem batchFacts {fs : Calls.Package} {work : List Job} {batch : Graph}
    (ok : work.mapM (fun job => do return (job,← summarize fs job)) = some batch) :
    Faithful fs batch := by
  induction work generalizing batch with
  | nil =>
    simp only [List.mapM_nil,Option.pure_def,Option.some.injEq] at ok
    subst batch
    simp [Faithful]
  | cons head rest ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨first,one,many⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨effects,found,fst⟩ := Option.bind_eq_some_iff.mp one
    cases Option.some.inj fst
    obtain ⟨tail,later,tailEq⟩ := Option.bind_eq_some_iff.mp many
    cases Option.some.inj tailEq
    intro job es hit
    rcases List.mem_cons.mp hit with eq | mem
    · cases eq
      exact found
    · exact ih later job es mem

theorem drawing {fs : Calls.Package} {n g work result}
    (initial : Faithful fs g) (ok : draw fs n g work = some result) : Faithful fs result := by
  induction n generalizing g work with
  | zero =>
    cases work with
    | nil => exact (Option.some.inj ok) ▸ initial
    | cons => simp [draw] at ok
  | succ n ih =>
    cases work with
    | nil =>
      simp [draw] at ok
      exact ok ▸ initial
    | cons head rest =>
      rw [draw] at ok <;> try simp
      obtain ⟨batch,computed,next⟩ := Option.bind_eq_some_iff.mp ok
      apply ih _ next
      intro job es hit
      rcases List.mem_append.mp hit with new | prior
      · exact batchFacts computed job es new
      · exact initial job es prior

inductive Via (fs : Calls.Package) (root : Job) : Job → Prop where
  | here : Via fs root root
  | step {key dst es p} : Via fs root key → summarize fs key = some es →
      Effect.enter p dst ∈ es → Via fs root dst

theorem resolvedPath {fs : Calls.Package} {n root g key loc}
    (built : draw fs n [] [root] = some g) (ok : examine g root loc = some none)
    (actual : Via fs root key) :
    ∃ es, summarize fs key = some es ∧ ∀ p, Effect.operation p ∉ es := by
  have exactGraph : Faithful fs g := drawing (by simp [Faithful]) built
  have transfer : ∀ k es, g.lookup k = some es → summarize fs k = some es := by
    intro k es h
    obtain ⟨left,right,eq,_⟩ := List.lookup_eq_some_iff.mp h
    exact exactGraph k es (by simp [eq])
  have reached : Reaches g root key := by
    induction actual with
    | here => exact .here
    | @step name dst es p _ source edge ih =>
      obtain ⟨body,h,_⟩ := noOperation ok ih
      have eq := Option.some.inj ((transfer name body h).symm.trans source)
      subst body
      exact .step ih h edge
  obtain ⟨body,h,absence⟩ := noOperation ok reached
  exact ⟨body,transfer key body h,absence⟩

end Production.Standard.Attributes

namespace Production.Corrections
open PartC Native
set_option autoImplicit false

theorem replayHonors {w : SourceWrite} {changes ts ps e z}
    (accepted : replay w changes)
    (tokens : ThorFrontLex.scan w.prior 0 = some ts) (parsed : zones w.prior ts = some ps)
    (changed : e ∈ changes) (bound : z ∈ ps) : Protected.permitsEdit z w.prior e = true := by
  apply eachChange _ parsed changed bound
  cases after : ThorFrontLex.scan w.updated 0 with
  | none => simp [replay,tokens,after] at accepted
  | some actual =>
    simp [replay,tokens,after] at accepted
    split at accepted
    · exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp accepted).1).1
    · contradiction

end Production.Corrections
