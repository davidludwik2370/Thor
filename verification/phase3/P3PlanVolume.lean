import P3RealizePlan

/- Account for the queue exactly. Processing one request consumes one
   occurrence. Only newly visited files may add occurrences. A repeated
   path or a back edge consumes its occurrence even if it adds no file. -/
namespace Production.Standard.Flow.Realize
open PartC Physical
open ThorShipReads (World run)
set_option autoImplicit false

variable {w : World} {edges : Physical.Imports} {root : Request} {q r : Walk}

private theorem produced {pages : List ThorFrontDiscovery.Entry} {added : List (List Request)}
    (read : pages.mapM edges = some added) :
    pages.flatMap (fun e => (edges e).getD []) = added.flatten := by
  induction pages generalizing added with
  | nil => simp at read; subst added; rfl
  | cons e rest ih =>
    simp only [List.mapM_cons,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at read
    obtain ⟨xs,hit,tail,next,rfl⟩ := read
    simp [hit,ih next]

theorem account (more : q.pending ≠ []) (advanced : run w (advance edges q) = some r) :
    volume q.sources edges + r.pending.length + 1 =
      volume r.sources edges + q.pending.length := by
  cases queue : q.pending with
  | nil => contradiction
  | cons req rest =>
    rw [advance,queue] at advanced
    simp only at advanced
    split at advanced
    · cases advanced
      simp [Nat.add_assoc]
    · rw [ThorShipReads.chain] at advanced
      obtain ⟨es,_,loaded⟩ := Option.bind_eq_some_iff.mp advanced
      cases h : (unseen q.sources es).mapM edges with
      | none => rw [h] at loaded; contradiction
      | some extra =>
        rw [h] at loaded
        cases loaded
        simp only [volume,List.length_append,List.length_cons,List.flatMap_append,produced h]
        omega

theorem replayPrefix (steps : Walked w edges root q) :
    ∃ used, used + q.pending.length = volume q.sources edges ∧
      ∀ rest, run w (walk edges (used+rest) (Physical.initial root)) = run w (walk edges rest q) := by
  induction steps with
  | start => exact ⟨0,rfl,by simp⟩
  | @more a b _ more advanced ih =>
    obtain ⟨used,count,replayAll⟩ := ih
    have balance := account more advanced
    refine ⟨used+1,by omega,?_⟩
    intro rest
    rw [Nat.add_assoc,Nat.add_comm 1 rest,replayAll,walk]
    simp only [List.isEmpty_iff,more,↓reduceIte,ThorShipReads.chain,Search.hit advanced,
      Option.bind_some]

-- A completed walk needs no additional request. For the other case,
-- distinguish an actual negative reply from an unavailable observation.
theorem enough {pages} (steps : Walked w edges root q)
    (fits : volume q.sources edges ≤ volume pages edges)
    (last : q.pending = [] ∨ run w (Search.recover (advance edges q)) = some none) :
    run w (graph pages root edges) = some q := by
  obtain ⟨used,count,replayAll⟩ := replayPrefix steps
  unfold graph
  have rest : used + (volume pages edges - used) = volume pages edges := by omega
  rw [← rest,replayAll]
  rcases last with done|failed
  · cases volume pages edges - used <;> simp [walk,done,run]
  · by_cases done : q.pending = []
    · cases volume pages edges - used <;> simp [walk,done,run]
    have pending : q.pending.length ≠ 0 := fun h => done (List.length_eq_zero_iff.mp h)
    cases h : volume pages edges - used with
    | zero => omega
    | succ n =>
      rw [walk]
      simp [done,ThorShipReads.chain,failed,run]

theorem completeProject (path : Walked w edges root q) (done : q.pending = []) :
    run w (graph q.sources root edges) = Discovery.discover w edges root :=
  (enough path (Nat.le_refl _) (.inl done)).trans (Discovery.reached.mpr ⟨path,.inl done⟩).symm

theorem coveredGraph {pages} {next : Option Walk → Plan}
    (steps : Walked w edges root q)
    (fits : volume q.sources edges ≤ volume pages edges)
    (last : q.pending = [] ∨ run w (Search.recover (advance edges q)) = some none)
    (later : Covered pages w (next (some q))) :
    Covered pages w (.graph root edges next) :=
  ⟨q,enough steps fits last,later⟩

-- A genuine negative file answer is observable. An unobserved
-- request cannot be passed off as that answer.
namespace VolumeTests
def first := Request.single "/p" "first.thor"
def second := Request.single "/p" "second.thor"
def disk : World
  | .file "/p" "first.thor" => some (.data [1])
  | .file "/p" "second.thor" => some (.data [2])
  | _ => some .missing
def cyclic : Physical.Imports := fun e =>
  if e.name == "first.thor" then some [second,second] else some [first]
def pages := [ThorFrontDiscovery.Entry.mk "/p" "first.thor" [1],
    ThorFrontDiscovery.Entry.mk "/p" "second.thor" [2]]

-- Four occurrences, two files. Repeats neither extend the frontier
-- indefinitely nor license treating a short enumeration as complete.
example : volume pages cyclic = 4 := by decide +kernel
example : (run disk (graph pages first cyclic)).map (fun q =>
    (q.pending,q.visited,q.sources)) = some ([],[second,first],pages) := by decide +kernel
example : (run disk (graph (pages.take 1) first cyclic)).isNone := by decide +kernel
example : (run disk (graph [] (.single "/p" "absent.thor") cyclic)).map
    (fun q => q.pending) = some [.single "/p" "absent.thor"] := by decide +kernel
example : (run (fun _ => none) (graph [] (.single "/p" "absent.thor") cyclic)).isNone :=
  by decide +kernel
end VolumeTests

end Production.Standard.Flow.Realize
