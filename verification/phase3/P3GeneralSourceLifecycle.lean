import P3GeneralSourceOrder

/- One environment of bodies for the complete process. No initializer
   runs during name lookup or as part of a recursive call to main.
   Fini is ordinary continuation code, not an unconditional defer. -/
namespace Production.Standard.General.Source.Raw.Startup
open PartC (Site Callee)
open Sequence.Fold Check Resolved.Core
set_option autoImplicit false

variable {s : Universe} {cmd : Argv.Command}

structure Stages where
  early : List Callee
  main : Callee
  late : List Callee

def phases (root : Callee) (xs : Members s cmd) : Stages :=
  ⟨collect .init xs, root, (collect .fini xs).reverse⟩

def Stages.calls (x : Stages) := x.early ++ x.main :: x.late

theorem registration {a} {ms xs : Members s cmd} (ok : arrange a ms = some xs)
    (keys : (ms.map Member.key).Nodup) (root k : Callee) :
    let stages := phases root xs
    stages.early.Nodup ∧ stages.late.Nodup ∧
    (k ∈ stages.early ↔ ∃ m ∈ ms, m.tags.hooks = [.init] ∧ (m.key,[]) = k) ∧
    (k ∈ stages.late ↔ ∃ m ∈ ms, m.tags.hooks = [.fini] ∧ (m.key,[]) = k) := by
  simp only [phases,List.mem_reverse]
  exact ⟨once ok keys _,(List.reverse_perm _).nodup_iff.mpr (once ok keys _),exactly ok _ _,exactly ok _ _⟩

def program (xs : Members s cmd) (root : Callee) : Control.Project Item :=
  let stages := phases root xs
  let graph := Body.executableBody (allRows xs) root
  {graph with entry := fun
    | .start .. => some (Control.ordered (stages.calls.map Equations.enterMain))
    | .invoke .. => none}

def assembled (xs : Members s cmd) (root : Callee) :=
  let rs := allRows xs
  (phases root xs).calls.all (Body.closes rs)

-- All active procedures pass the identical local rule. Check the
-- enclosing sequence for disjoint keys and a closed dispatch table.
def prepare (s : Universe) (i : Origins.Prepared) :
    Option (Callee × Members s (Requests.project i.command)) := do
  let .ready := review s i | none
  let a := Question.answers (← Question.solve s)
  let main ← entry i s a
  let ms ← entries s a (Requests.project i.command)
  let xs ← arrange a ms
  guard (assembled xs main)
  return (main,xs)

theorem checked {i main xs} (ok : prepare s i = some (main,xs)) :
    ∃ ds ms, Question.solve s = some ds ∧
      entry i s (Question.answers ds) = some main ∧
      entries s (Question.answers ds) (Requests.project i.command) = some ms ∧
      arrange (Question.answers ds) ms = some xs ∧
      (xs.map Member.key).Nodup ∧ (∀ m ∈ xs, lifecycle m = .ready) ∧
      assembled xs main := by
  unfold prepare at ok
  cases pass : review s i <;> rw [pass] at ok <;> try contradiction
  obtain ⟨ds,ms,solved,found,_,_,_,_,_,_,hooks⟩ := Check.reviewed pass
  simp only [solved,found,Bind.bind,Option.bind_some,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨k,start,ys,order,_,joined,rfl,rfl⟩ := ok
  have perm := permutation order
  exact ⟨ds,ms,solved,start,found,order,(perm.map Member.key).nodup_iff.mpr (Check.complete found).2.1,
    fun m mem => hooks m (perm.mem_iff.mp mem),by simpa [guard] using joined⟩

private theorem nonemptySub {x : Specialization} (eq : x.substitution = some []) : False := by
  simp only [Specialization.substitution,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at eq
  obtain ⟨_,_,_,guarded,_,_,eq⟩ := eq
  simp only [List.append_eq_nil_iff,List.map_eq_nil_iff] at eq
  simp [guard,eq.1.1,eq.1.2,eq.2] at guarded

-- Every scheduled call resolves to exactly the checked procedure.
-- This covers hooks that are unreachable from main.
theorem linked {i main xs} (ok : prepare s i = some (main,xs)) {k}
    (used : k ∈ (phases main xs).calls) :
    ∃ ds, Question.solve s = some ds ∧
      represents s (Question.answers ds) (Body.bodies (allRows xs)) k := by
  obtain ⟨ds,ms,solved,mainAt,found,order,_,_,closed⟩ := checked ok
  have hit := List.all_eq_true.mp closed _ used
  have n := List.all_eq_true.mp hit _ List.mem_cons_self
  obtain ⟨r,unique⟩ := List.length_eq_one_iff.mp (beq_iff_eq.mp n)
  have mem : r ∈ Body.choices (allRows xs) k := by rw [unique]; simp
  obtain ⟨inside,key⟩ := List.mem_filter.mp mem
  have same : r.proc.head.key = k := of_decide_eq_true key
  have empty : k.2 = [] := by
    simp only [phases,Stages.calls,List.mem_append,List.mem_cons,List.mem_reverse,collect,
      List.mem_map] at used
    rcases used with ⟨_,_,rfl⟩|rfl|⟨_,_,rfl⟩
    · rfl
    · simp only [entry,bind,Option.bind_eq_some_iff] at mainAt
      obtain ⟨_,_,_,_,chosen⟩ := mainAt
      exact congrArg Prod.snd (Types.sourceHead (mainOrigin chosen).2).1
    · rfl
  rcases List.mem_append.mp inside with plain|poly
  · obtain ⟨m,has,code⟩ := List.mem_filterMap.mp plain
    have body := regular found ((permutation order).mem_iff.mp has) code
    refine ⟨_,solved,r.proc,by rw [Body.agrees,unique]; rfl,?_⟩
    rw [← same]
    exact (Body.origin body).1
  · obtain ⟨⟨e,v⟩,belongs,eq⟩ := List.mem_map.mp poly
    cases eq
    obtain ⟨m,mem,here⟩ := List.mem_flatMap.mp belongs
    have made : Body.specialized s (Question.answers ds) _ e = some v :=
      ((Check.complete found).2.2 m ((permutation order).mem_iff.mp mem)).2 _ here
    obtain ⟨h,x,_,_,sub,_⟩ := Body.specializedOrigin made
    rw [h] at same
    rw [same,empty] at sub
    exact False.elim (nonemptySub sub)

end Production.Standard.General.Source.Raw.Startup
