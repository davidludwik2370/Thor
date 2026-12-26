import P3Flow

/- A source rule may need an arbitrarily deep graph of imports. There
   is no a priori depth bound on the tree of possible filesystem replies.
   Stop at the first failed step or at a closed frontier. Keep those two
   outcomes distinct, including when a failure has no positive reply. -/
namespace Production.Discovery
open Physical
open ThorShipReads (World run)
open ThorFrontDiscovery (Entry)
set_option autoImplicit false

variable {w : World} {follow : Physical.Imports} {root : Request} {q : Walk}

def Halt (w : World) (follow : Physical.Imports) (q : Walk) :=
  q.pending = [] ∨ run w (advance follow q) = none

def step (w : World) (follow : Physical.Imports) (q : Walk) : Walk :=
  if q.pending = [] then q else (run w (advance follow q)).getD q

def after (w : World) (follow : Physical.Imports) (root : Request) : Nat → Walk
  | 0 => initial root
  | n+1 => step w follow (after w follow root n)

theorem history (w follow root n) : Walked w follow root (after w follow root n) := by
  induction n with
  | zero => exact .start
  | succ n ih =>
    rw [after,step]
    split
    · exact ih
    · rename_i more
      cases h : run w (advance follow (after w follow root n)) with
      | none => exact ih
      | some next => exact .more ih more h

theorem finite (h : Walked w follow root q) : ∃ n, after w follow root n = q := by
  induction h with
  | start => exact ⟨0,rfl⟩
  | more _ pending next ih =>
    obtain ⟨n,hit⟩ := ih
    exact ⟨n+1,by simp [after,hit,step,pending,next]⟩

theorem stable {n} (read : after w follow root n = q) (stop : Halt w follow q) (k : Nat) :
    after w follow root (n+k) = q := by
  induction k with
  | zero => exact read
  | succ k ih =>
    rw [Nat.add_succ,after,ih,step]
    rcases stop with done|bad
    · exact ite_eq_left done
    · simp [bad]

theorem unique {r} (a : Walked w follow root q) (b : Halt w follow q)
    (c : Walked w follow root r) (d : Halt w follow r) : q = r := by
  obtain ⟨i,x⟩ := finite a
  obtain ⟨j,y⟩ := finite c
  have z := stable y d i
  rw [Nat.add_comm] at z
  exact (stable x b j).symm.trans z

noncomputable def discover (w : World) (follow : Physical.Imports) (root : Request) : Option Walk := by
  classical
  exact if h : ∃ r, Walked w follow root r ∧ Halt w follow r then some h.choose else none

theorem reached : discover w follow root = some q ↔ Walked w follow root q ∧ Halt w follow q := by
  unfold discover
  split
  · rename_i h
    exact ⟨fun eq => Option.some.inj eq ▸ h.choose_spec,
      fun ⟨walk,halt⟩ => congrArg some (unique h.choose_spec.1 h.choose_spec.2 walk halt)⟩
  · rename_i h
    exact ⟨by intro eq; contradiction,fun p => (h ⟨_,p⟩).elim⟩

theorem atDepth {n} (h : after w follow root n = q) (stop : Halt w follow q) :
    discover w follow root = some q :=
  reached.mpr ⟨h ▸ history w follow root n,stop⟩

-- A successful read can only introduce imports of actual file bytes.
theorem original {req es e} (loaded : run w (files req) = some es) (mem : e ∈ es) :
    w (.file e.dir e.name) = some (.data e.raw) := by
  cases req with
  | single d f =>
    simp only [files,ThorShipReads.chain,Option.bind_eq_some_iff,run,Option.some.injEq] at loaded
    obtain ⟨v,yes,rfl⟩ := loaded
    cases List.mem_singleton.mp mem
    obtain ⟨dir,name,get⟩ := ThorShipInput.bytes.mp yes
    rw [dir,name,get]
  | package path view =>
    obtain ⟨_,_,_,_,_,read⟩ := exactPackage loaded
    obtain ⟨eq,_,hit⟩ := (read e).mp mem
    rw [eq,hit]

theorem requested {es : List Entry} {edges} {req : Request}
    (ok : es.mapM follow = some edges) (mem : req ∈ edges.flatten) :
    ∃ e ∈ es, ∃ needs, follow e = some needs ∧ req ∈ needs := by
  induction es generalizing edges with
  | nil => simp at ok; subst edges; contradiction
  | cons e es ih =>
    simp only [List.mapM_cons,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨ds,left,rest,right,rfl⟩ := ok
    rcases List.mem_append.mp (List.flatten_cons ▸ mem) with first|others
    · exact ⟨e,List.mem_cons_self,ds,left,first⟩
    · obtain ⟨v,wit,tail,get,used⟩ := ih right others
      exact ⟨v,List.mem_cons_of_mem _ wit,tail,get,used⟩

def Encloses (w : World) (follow : Physical.Imports) (all : List Request) :=
  ∀ e : Entry, w (.file e.dir e.name) = some (.data e.raw) →
    ∀ imports, follow e = some imports → ∀ req ∈ imports, req ∈ all

theorem bounded {x : PartC.Input} (finiteStore : Scope.Store x)
    (follow : Physical.Imports) (root : Request) :
    ∃ all, root ∈ all ∧ Encloses (effective x) follow all := by
  obtain ⟨keys,covered⟩ := finiteStore.2.2.2.1
  let calls : String × String → List Request := fun k =>
    match effective x (.file k.1 k.2) with
    | some (.data bs) => (follow ⟨k.1,k.2,bs⟩).getD []
    | _ => []
  refine ⟨root :: keys.flatMap calls,List.mem_cons_self,?_⟩
  intro e actual imports ok r used
  apply List.mem_cons_of_mem
  refine List.mem_flatMap.mpr ⟨(e.dir,e.name),(covered _ _ _ actual).1,?_⟩
  simp [calls,actual,ok,used]

theorem stays {all} (cover : Encloses w follow all) (first : root ∈ all)
    (walk : Walked w follow root q) : ∀ r ∈ q.pending, r ∈ all := by
  induction walk with
  | start => simpa [initial]
  | @more prev next _ pending loaded ih =>
    cases eq : prev.pending with
    | nil => contradiction
    | cons r rs =>
      rw [advance,eq] at loaded
      simp only [eq,List.mem_cons] at ih
      simp only at loaded
      split at loaded
      · cases loaded
        exact fun _ m => ih _ (.inr m)
      · rw [ThorShipReads.chain] at loaded
        obtain ⟨es,read,got⟩ := Option.bind_eq_some_iff.mp loaded
        cases h : (unseen prev.sources es).mapM follow with
        | none => rw [h] at got; contradiction
        | some edges =>
          rw [h] at got
          cases got
          intro req mem
          rcases List.mem_append.mp mem with left|right
          · obtain ⟨e,inBatch,needs,selected,used⟩ := requested h left
            exact cover e (original read (List.mem_filter.mp inBatch).1) needs selected req used
          · exact ih _ (.inr right)

-- This uses positive file lookups, not an assumed finite set of possible
-- path spellings. Symlinks and duplicate/cyclic imports are allowed.
theorem total {x : PartC.Input} (store : Scope.Store x)
    (follow : Physical.Imports) (root : Request) :
    ∃ r, discover (effective x) follow root = some r := by
  obtain ⟨all,first,cover⟩ := bounded store follow root
  let w := effective x
  let size := fun q : Walk => (remaining all q, q.pending.length)
  have finish : ∀ n, ∀ q, size q = n → Walked w follow root q →
      ∃ r, Walked w follow root r ∧ Halt w follow r := by
    intro n
    induction n using (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf.induction with
    | h n ih =>
      rintro q rfl path
      by_cases finished : q.pending = []
      · exact ⟨q,path,.inl finished⟩
      cases h : run w (advance follow q) with
      | none => exact ⟨q,path,.inr h⟩
      | some r =>
        have smaller := progress w follow q r all (stays cover first path) finished h
        exact ih (size r) smaller r rfl (.more path finished h)
  obtain ⟨r,path,done⟩ := finish _ _ rfl .start
  exact ⟨r,reached.mpr ⟨path,done⟩⟩

end Production.Discovery

/- Connect the walk to the actual selection pass used by the worksheet.
   The queue also accumulates a journal. Never assume that capturing
   replies succeeds, or that all imports can be parsed. -/
namespace Production.Load
open PartC Physical Scaffold
open ThorShipReads (run capture)
set_option autoImplicit false

def follows (s : Session) := Imports.queue s.library s.config

theorem liftWalk {s : Session} {q : Walk}
    (path : Walked (effective s.input) (follows s) s.root q)
    (d : Driver) (a : Attempt) :
    ∃ log, ∀ y, Runs (loader d) a (State.directory ⟨s,q,log⟩) y →
      Runs (loader d) a (State.directory (enqueue s)) y := by
  induction path with
  | start => exact ⟨[],fun _ h => h⟩
  | @more prev next _ pending load ih =>
    obtain ⟨log,rest⟩ := ih
    rw [← ThorShipReads.agreement] at load
    obtain ⟨⟨walk,trace⟩,captured,same⟩ := Option.map_eq_some_iff.mp load
    change walk = next at same
    subst walk
    refine ⟨log ++ trace,fun y h => rest _ (.next ?_ h)⟩
    change step d a (.directory ⟨s,prev,log⟩) = _
    simp [step,pending,expand,← show follows s = Imports.queue s.library s.config from rfl,captured]
    rfl

theorem ends (d : Driver) (a : Attempt) (x : Input) (store : Scope.Store x) :
    ∃ y, Runs (loader d) a ((loader d).enter a x) y := by
  cases opts : readOptions d a.platform x with
  | none => exact ⟨.refused (d.failure a.platform x .options),.halt (by simp [loader,step,opts])⟩
  | some s =>
    have fs : Scope.Store s.input := (configured opts).1.symm ▸ store
    obtain ⟨r,read⟩ := Discovery.total fs (follows s) s.root
    obtain ⟨walk,stop⟩ := Discovery.reached.mp read
    obtain ⟨log,path⟩ := liftWalk (s := s) walk d a
    let q : Queue := ⟨s,r,log⟩
    have enter : ∀ y, Runs (loader d) a (State.directory q) y →
        Runs (loader d) a ((loader d).enter a x) y :=
      fun _ ran => .next (by simp [loader,step,opts]) (path _ ran)
    by_cases done : r.pending = []
    · have resources : ∀ y, Runs (loader d) a (State.resources q) y →
          Runs (loader d) a ((loader d).enter a x) y :=
        fun _ h => enter _ (.next (by simp [loader,step,q,done]) h)
      cases aux : readSettings d q with
      | none =>
        exact ⟨.refused (d.failure a.platform s.input (.incomplete r)),
          resources _ (.halt (by unfold readSettings at aux; simp [loader,step,aux]; rfl))⟩
      | some pair =>
        obtain ⟨v,tr⟩ := pair
        refine ⟨.done (assemble a.platform q v tr),
          resources _ (.next (t := State.prepared q v tr) ?_ (.halt rfl))⟩
        unfold readSettings at aux; simp [loader,step,aux] <;> rfl
    · have missed := stop.resolve_left done
      rw [← ThorShipReads.agreement] at missed
      have off := Option.map_eq_none_iff.mp missed
      refine ⟨.refused (d.failure a.platform s.input (.incomplete r)), enter _ (.halt ?_)⟩
      simp [loader,step,q,done,expand,← show follows s = Imports.queue s.library s.config from rfl,off]

theorem progresses (p : Parts) (kind : Selection) :
    AdvancesFinish (implementation p).load (implementation p).allowed
      (implementation p).source kind := by
  intro a x i j req path _ next
  have h : Scope.admitted p.spec.equipment p.spec.laws a.platform x := req.1.1
  obtain ⟨_,entry,_⟩ := h
  obtain ⟨_,ran⟩ := ends p.driver a x entry.2.1
  exact FinitePass.finite (FinitePass.tail (.advance path next) ran)

end Production.Load
