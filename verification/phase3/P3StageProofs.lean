import P3Schedule

/- Search is over sites in a finite typed package. The time spent
   running any particular request has no corresponding upper bound. -/
namespace Production.Standard.Stage
open PartC Calls
set_option autoImplicit false

def Here (keys : List Id) (done : Values) (r : Request) :=
  r.id ∈ keys ∧ done.lookup r.id = none
def Fresh (keys : List Id) (done : Values) (q : Option Request) :=
  ∀ r, q = some r → Here keys done r

variable {keys : List Id} {done : Values}
theorem empty : Fresh keys done none := by intro _ eq; contradiction
theorem either {a b} (left : Fresh keys done a) (right : Fresh keys done b) :
    Fresh keys done (a <|> b) := by
  cases a with
  | none => exact right
  | some => exact left

def Covers (keys : List Id) (key : String) (xs : List (Site × List Step)) :=
  ∀ x ∈ xs, (key,x.1) ∈ keys

theorem both {key a b} (ok : Covers keys key (a ++ b)) :
    Covers keys key a ∧ Covers keys key b :=
  ⟨fun _ h => ok _ (List.mem_append_left _ h), fun _ h => ok _ (List.mem_append_right _ h)⟩

theorem scanFresh (key : String) (book : Values) (all : List Id) (s : Pass) (code : List Step) :
    Covers all key (sites code) → Fresh all book s.first →
      Fresh all book (scan key book s code).first := by
  induction s,code using scan.induct key book (motive_1 := fun s x =>
    Covers all key (atStep x) → Fresh all book s.first →
      Fresh all book (visit key book s x).first) with
  | case1 s p ty retain body v h _ =>
    rename_i _ pre
    rw [visit.eq_def]; simp only [h]
    exact pre
  | case2 s p ty retain body h ih =>
    rename_i covered pre
    rw [visit.eq_def]; simp only [h,Pass.emit]
    rw [atStep] at covered
    apply either pre
    apply either (ih (fun _ mem => covered _ (List.mem_cons_of_mem _ mem)) empty)
    intro r eq
    cases eq
    exact ⟨covered _ List.mem_cons_self,h⟩
  | case3 s skip rhs ih =>
    rename_i covered pre
    rw [visit.eq_def]; simp only [Pass.emit]
    apply either pre
    split
    · exact empty
    · exact ih (by rwa [atStep] at covered) empty
  | case4 s p yes no _ a b =>
    rename_i covered pre
    rw [visit.eq_def]; simp only [Pass.emit]
    rw [atStep] at covered
    apply either pre
    apply either
    · split
      · exact empty
      · exact a (both covered).1 empty
    · split
      · exact empty
      · exact b (both covered).2 empty
  | case5 s p cond body a b =>
    rename_i covered pre
    rw [visit.eq_def]; simp only [Pass.emit]
    rw [atStep] at covered
    apply either pre
    apply either (a (both covered).1 empty)
    split
    · exact empty
    · exact b (both covered).2 empty
  | case6 s k h1 h2 h3 h4 =>
    rename_i _ pre
    cases k <;> first | exact either pre empty | (exfalso; solve_by_elim [rfl])
  | case7 s => intro _ h; exact h
  | case8 s k rest h ih =>
    intro covered pre
    rw [scan]
    rw [sites] at covered
    exact ih (both covered).2 (h (both covered).1 pre)

theorem requested {src : Calls.Package} {r}
    (member : r ∈ (prepare src done).2) :
    Here (locations src) done r := by
  obtain ⟨t,ht,result⟩ := List.mem_filterMap.mp member
  obtain ⟨⟨key,f⟩,mem,rfl⟩ := List.mem_map.mp ht
  have covered : Covers (locations src) key (sites f.code) := by
    intro x h
    exact List.mem_flatMap.mpr ⟨(key,f),mem,List.mem_map.mpr ⟨x,h,rfl⟩⟩
  exact scanFresh key done _ {} f.code covered empty r result

theorem selected {src : Calls.Package} {r e}
    (ok : choose (prepare src done).1 (prepare src done).2 = some (r,e)) :
    Here (locations src) done r ∧ e = analyze (prepare src done).1 r ∧ e.pending = false := by
  obtain ⟨ys,x,zs,eq,picked,_⟩ := List.findSome?_eq_some_iff.mp ok
  have mem : x ∈ (prepare src done).2 := by rw [eq]; simp
  dsimp only at picked
  split at picked
  · contradiction
  · rename_i h
    cases picked
    exact ⟨requested mem,rfl,by simpa using h⟩

theorem absentKey {r : Request} (fresh : done.lookup r.id = none) :
    r.id ∉ done.map Prod.fst := by
  intro inDone
  obtain ⟨x,hx,eq⟩ := List.mem_map.mp inDone
  have different := List.lookup_eq_none_iff.mp fresh x hx
  simp [eq] at different

-- Every selected site consumes a fresh key from the original program.
-- Even if syntactic sites are counted redundantly, the fuel branch
-- cannot reject a ready request when arrange starts at locations.length.
theorem budget {src : Calls.Package} {r e}
    (ok : choose (prepare src done).1 (prepare src done).2 = some (r,e))
    (unique : (done.map Prod.fst).Nodup)
    (within : done.map Prod.fst ⊆ locations src) :
    done.length < (locations src).length := by
  have ⟨inside,fresh⟩ := (selected ok).1
  have absent := absentKey fresh
  have nd := List.nodup_cons.mpr ⟨absent,unique⟩
  have subset : r.id :: done.map Prod.fst ⊆ locations src := by
    intro x h
    rcases List.mem_cons.mp h with rfl | hx
    · exact inside
    · exact within hx
  simpa [Nat.lt_iff_add_one_le] using nd.length_le_of_subset subset

-- Increasing the structural budget by any amount cannot change a
-- schedule, including its continuation for each possible host value.
theorem enough (src : Calls.Package) (n extra : Nat) (done : Values)
    (unique : (done.map Prod.fst).Nodup)
    (within : done.map Prod.fst ⊆ locations src)
    (bound : (locations src).length ≤ done.length + n) :
    arrange src n done = arrange src (n + extra) done := by
  induction n generalizing done with
  | zero =>
    unfold arrange
    cases h : prepare src done with
    | mk fs todo =>
      cases todo with
      | nil => rfl
      | cons r rs =>
        dsimp only
        cases c : choose fs (r::rs) with
        | none => rfl
        | some choice =>
          obtain ⟨q,e⟩ := choice
          have hit : choose (prepare src done).1 (prepare src done).2 = some (q,e) := by rw [h]; exact c
          exact False.elim ((Nat.not_lt_of_ge bound) (budget hit unique within))
  | succ n ih =>
    rw [Nat.succ_add]
    unfold arrange
    cases h : prepare src done with
    | mk fs todo =>
      cases todo with
      | nil => rfl
      | cons r rs =>
        dsimp only
        cases c : choose fs (r::rs) with
        | none => rfl
        | some choice =>
          obtain ⟨q,e⟩ := choice
          have hit : choose (prepare src done).1 (prepare src done).2 = some (q,e) := by rw [h]; exact c
          dsimp only
          cases halt : e.stopped with
          | some => rfl
          | none =>
            have ⟨mem,fresh⟩ := (selected hit).1
            have absent := absentKey fresh
            apply congrArg (Schedule.compute fs q)
            funext d
            apply ih
            · exact List.nodup_cons.mpr ⟨absent,unique⟩
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | other
              · exact mem
              · exact within other
            · simp only [List.length_cons]
              omega

theorem queried {key book s p t body value} (answer : List.lookup (key,p) book = some value) :
    (visit key book s (.required p t true body)).code = s.code ++ (scan key book {} body).code ∧
    (visit key book s (.required p t true body)).stack = some value :: s.stack := by
  simp [visit,answer,Pass.code]

theorem skipRight {s : Pass} {skip} (knownLeft : truth s.stack = some skip)
    (key book rhs) : (visit key book s (.short skip rhs)).first = s.first := by
  simp [visit,knownLeft,Pass.emit]

def rejection (steps : Nat) : Schedule → Option Cause
  | .ready _ => none
  | .reject c => some c
  | .compute fs r next => do
    let result ← Flow.finish steps (start fs r)
    match Host.answer .value result.result with
    | none =>
      -- Require a real trap. In particular a missing step budget, an
      -- unresolved activation or a failed access cannot certify rejection.
      match result.result with
      | .trapped .. => some (Flow.jobCause r.id.2 result.result)
      | _ => none
    | some vs => do
      let x ← restore r.ty vs
      rejection steps (next x)

theorem rejects {s steps c} (ran : rejection steps s = some c)
    (finish : Calls.Package → Flow.Runtime) (w es) :
    Flow.resolve w es (plan finish s) = some (.invalid c []) := by
  induction s generalizing es with
  | ready => contradiction
  | reject =>
    rw [rejection] at ran
    cases ran
    rfl
  | compute fs r next ih =>
    rw [rejection] at ran
    obtain ⟨z,finished,rest⟩ := Option.bind_eq_some_iff.mp ran
    rw [plan,Flow.resolve,Flow.completed finished]
    simp only [Flow.Answer.host]
    cases answer : Host.answer .value z.result with
    | none =>
      simp only [answer] at rest
      split at rest <;> try contradiction
      cases rest
      rfl
    | some vs =>
      simp only [answer] at rest
      obtain ⟨x,decoded,later⟩ := Option.bind_eq_some_iff.mp rest
      simp only [decoded,ih x later]

end Production.Standard.Stage

namespace Production.Standard
open PartC
set_option autoImplicit false
namespace Flow

-- Conversely, every accepted host result has a real finite execution.
-- In particular no intermediate failed access can produce a value.
theorem recovered {m : Machine} {start : Config m}
    {k clock : Nat} {q : Config m} {z : Host.End} {vs}
    (ran : Host.Process.eval (work start) k clock q = some z)
    (good : Host.answer .value z.reason = some vs) :
    finish k q = some ⟨z.effects,z.reason,z.final⟩ := by
  induction k generalizing q z clock with
  | zero => contradiction
  | succ k ih =>
    have ran := (Host.Process.eval.eq_2 (work start) clock q k).symm.trans ran
    have reduced : (work start).step clock q = hostStep q := rfl
    rw [reduced,hostStep] at ran
    rw [finish]
    cases step : first q with
    | inl r =>
      simp only [step,Option.some.injEq] at ran
      cases ran
      rfl
    | inr e =>
      by_cases h : passes q.1 e.access = true
      · simp only [step,h,↓reduceIte] at ran
        obtain ⟨tail,done,rfl⟩ := Option.map_eq_some_iff.mp ran
        simp only [h,↓reduceIte,ih done good,Option.map_some]
      · simp only [step,h] at ran
        cases ran
        contradiction

theorem longer {m : Machine} {q : Config m} {k j ans}
    (ran : finish k q = some ans) (le : k ≤ j) :
    finish j q = some ans := by
  induction k generalizing q j ans with
  | zero => contradiction
  | succ k ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [finish] at ran ⊢
      split at ran <;> rename_i step
      · exact ran
      · split at ran
        · rename_i ok
          obtain ⟨tail,done,rfl⟩ := Option.map_eq_some_iff.mp ran
          simp only [ok,↓reduceIte,ih done (Nat.le_of_succ_le_succ le),Option.map_some]
        · contradiction

end Flow
namespace Stage

theorem replayMore {s k j witness} (ran : replay k s = some witness) (le : k ≤ j) :
    replay j s = some witness := by
  induction s generalizing witness with
  | reject => contradiction
  | ready => exact ran
  | compute fs r next ih =>
    simp only [replay,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ran
    obtain ⟨result,ran,vs,answer,x,decoded,tail,rest,rfl⟩ := ran
    simp only [replay,Flow.longer ran le,answer,decoded,ih x rest,Option.bind_some,
      bind,pure]

theorem exhaustive {s finish w es b}
    (ok : Flow.resolve w es (plan finish s) = some (.valid b)) :
    ∃ steps witness, replay steps s = some witness := by
  induction s generalizing es with
  | reject => simp [plan,Flow.resolve] at ok
  | ready fs => exact ⟨0,⟨fs,[],[]⟩,rfl⟩
  | compute fs r next ih =>
    rw [plan,Flow.resolve] at ok
    cases finished : Host.Process.result (Flow.work (start fs r)) with
    | none => rw [finished] at ok; contradiction
    | some z =>
      simp only [finished] at ok
      cases answer : Host.answer .value z.reason with
      | none => simp [answer,Flow.badJob] at ok
      | some vs =>
        simp only [answer] at ok
        cases decoded : restore r.ty vs with
        | none => simp [decoded,Flow.resolve] at ok
        | some d =>
          rw [decoded] at ok
          obtain ⟨k,ran⟩ := Host.Process.finished.mp finished
          have execution := Flow.recovered (start := start fs r) (q := start fs r) ran answer
          obtain ⟨j,tail,rest⟩ := ih d ok
          refine ⟨max k j,⟨tail.code,(r.id,d)::tail.values,z.effects ++ tail.events⟩,?_⟩
          simp only [replay,Flow.longer execution (Nat.le_max_left k j),answer,decoded,
            replayMore rest (Nat.le_max_right k j),Option.bind_some,bind,pure]

theorem meaning {s finish w es b} :
    Flow.resolve w es (plan finish s) = some (.valid b) ↔
    ∃ steps witness, replay steps s = some witness ∧
      b = Flow.runtime (finish witness.code) (es ++ witness.events) := by
  constructor
  · intro ok
    obtain ⟨n,x,ran⟩ := exhaustive ok
    have eq := ok.symm.trans (delivers ran finish w es)
    cases eq
    exact ⟨n,x,ran,rfl⟩
  · rintro ⟨_,_,ran,rfl⟩
    exact delivers ran finish w es

-- This is a statement about every successful trace, including
-- branches chosen after a host result and calls between specializations.
def Trace (src : Calls.Package) (done : Values) (out : Witness) :=
  (out.values.map Prod.fst).Nodup ∧
  ∀ k ∈ out.values.map Prod.fst, k ∈ locations src ∧ k ∉ done.map Prod.fst

theorem traceReady {src done steps fs out}
    (ok : replay steps (.ready fs) = some out) : Trace src done out := by
  rw [replay] at ok
  cases ok
  simp [Trace]

theorem traceSteps {src n done steps out}
    (ok : replay steps (arrange src n done) = some out) : Trace src done out := by
  induction n generalizing done out with
  | zero =>
    unfold arrange at ok
    cases pre : prepare src done with
    | mk fs todo =>
      rw [pre] at ok
      cases todo with
      | nil => exact traceReady ok
      | cons r tail =>
        dsimp only at ok
        split at ok
        · contradiction
        · split at ok <;> contradiction
  | succ n ih =>
    unfold arrange at ok
    cases pre : prepare src done with
    | mk fs todo =>
      rw [pre] at ok
      cases todo with
      | nil => exact traceReady ok
      | cons r tail =>
        dsimp only at ok
        cases choice : choose fs (r::tail) with
        | none => rw [choice] at ok; contradiction
        | some pair =>
          obtain ⟨q,e⟩ := pair
          have hit : choose (prepare src done).1 (prepare src done).2 = some (q,e) := by
            rw [pre]; exact choice
          have ⟨mem,fresh⟩ := (selected hit).1
          simp only [choice] at ok
          split at ok
          · contradiction
          · simp only [replay,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
            obtain ⟨_,_,_,_,x,_,after,rest,rfl⟩ := ok
            have ⟨unique,unused⟩ := ih rest
            refine ⟨List.nodup_cons.mpr ⟨fun h => (unused _ h).2 List.mem_cons_self,unique⟩,?_⟩
            intro key member
            rcases List.mem_cons.mp member with rfl|later
            · exact ⟨mem,absentKey fresh⟩
            · exact ⟨(unused _ later).1,fun old => (unused _ later).2 (List.mem_cons_of_mem _ old)⟩

theorem once {src steps out} (ok : replay steps (schedule src) = some out) :
    (out.values.map Prod.fst).Nodup ∧ out.values.map Prod.fst ⊆ locations src := by
  have trace : Trace src [] out := by
    unfold schedule at ok
    split at ok
    · exact traceReady ok
    · exact traceSteps ok
  exact ⟨trace.1,fun _ h => (trace.2 _ h).1⟩

end Stage
end Production.Standard
