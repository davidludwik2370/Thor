import P3SameProject

namespace Production.Discovery
open Physical
open ThorShipReads (World run)
open ThorFrontDiscovery (Entry)
set_option autoImplicit false

-- Replay only needs agreement on files actually seen. In particular,
-- an inaccessible or malformed unrelated package cannot be a premise.
def Agrees (f g : Physical.Imports) (es : List Entry) :=
  ∀ e ∈ es, f e = g e

theorem sameBatch {f g es} (ok : Agrees f g es) : es.mapM f = es.mapM g := by
  induction es with
  | nil => rfl
  | cons e tail ih =>
    rw [List.mapM_cons,List.mapM_cons,ok e List.mem_cons_self,
      ih (fun a h => ok a (List.mem_cons_of_mem _ h))]

theorem replay {w : World} {f g : Physical.Imports} {root q}
    (walk : Walked w f root q) (ok : Agrees f g q.sources) :
    Walked w g root q := by
  induction walk with
  | start => exact .start
  | @more prev next walk pending advanced ih =>
    cases ps : prev.pending with
    | nil => contradiction
    | cons r rs =>
      rw [advance,ps] at advanced
      simp only at advanced
      split at advanced
      · rename_i seen
        cases advanced
        exact .more (ih ok) pending (by simp [advance,ps,seen,run])
      · rename_i fresh
        rw [ThorShipReads.chain] at advanced
        obtain ⟨es,read,done⟩ := Option.bind_eq_some_iff.mp advanced
        cases batch : (unseen prev.sources es).mapM f with
        | none => rw [batch] at done; contradiction
        | some edges =>
          rw [batch] at done
          cases done
          have old : Agrees f g prev.sources :=
            fun e h => ok e (List.mem_append_left _ h)
          have more : Agrees f g (unseen prev.sources es) :=
            fun e h => ok e (List.mem_append_right _ h)
          refine .more (ih old) pending ?_
          simp [advance,ps,fresh,ThorShipReads.chain,read,← sameBatch more,batch,run]

theorem agreement {w f g root q} (walk : Walked w f root q)
    (closed : q.pending = []) (ok : Agrees f g q.sources) :
    discover w g root = some q :=
  reached.mpr ⟨replay walk ok,.inl closed⟩

end Production.Discovery

namespace Production.Load
open PartC Physical
set_option autoImplicit false

-- Successful load is an ordered equality, not a per-file membership
-- test. No missed files, additions, reordering, or substituted bytes.
theorem sameProject {d a x snapshot s f r}
    (built : execute (loader d) a x = .done snapshot)
    (start : readOptions d a.platform x = some s)
    (src : Walked (effective x) f s.root r) (closed : r.pending = [])
    (edges : Discovery.Agrees f (follows s) r.sources) :
    snapshot.image.disk = r.sources := by
  obtain ⟨⟨q,opts,log,⟨config,path,_⟩,stop,_,eq⟩,_⟩ := collected built
  have root := Option.some.inj (start.symm.trans config)
  subst s
  rw [(configured config).1] at path
  have same : q.walk = r := Discovery.unique path (.inl stop)
    (Discovery.replay src edges) (.inl closed)
  rw [eq]
  exact congrArg Walk.sources same

end Production.Load

namespace Production.Standard.Packages
open PartC
set_option autoImplicit false

-- One executable linked graph fixes the meaning of all three plain
-- commands. Neither the compiler's own resolution nor an assumption
-- about which files it reads occurs in this premise.
theorem chosen {env p x i n result} (entry : Scope.Entry env p x i)
    (a : Reference.readFile p i = none) (b : Blocks.recognize p i = none)
    (d : Calls.recognize p (Reviewed.canonical i) = none)
    (ok : probe (Physical.effective x) p (Reviewed.canonical i) n = some result)
    (more : Flow.Source) :
    Reviewed.standard env more p x =
      (Flow.resolve (Physical.effective x) [] result.plan).map (i.settings p,·) := by
  rw [Reviewed.afterScalar entry a]
  simp only [Blocks.extend,b,Reviewed.sharedSource,Calls.extend,d]
  rw [sufficient ok]

def missingAt (w : ThorShipReads.World) (c : Context) (q : Physical.Walk) :
    Option Missing.Origin := do
  let edges ← Missing.source c q.sources
  (ThorShipReads.run w (Missing.first edges)).join

theorem whenIncomplete {w c q edge} (pending : q.pending ≠ [])
    (hit : missingAt w c q = some edge) (entry fallback es) :
    Flow.resolve w es (finish c entry fallback (some q)) =
      some (.invalid (Missing.cause edge) []) := by
  cases got : Missing.source c q.sources with
  | none => simp [missingAt,got] at hit
  | some edges =>
    have h : ThorShipReads.run w (Missing.first edges) = some (some edge) := by
      cases read : ThorShipReads.run w (Missing.first edges) <;> simp_all [missingAt]
    simp only [finish,List.isEmpty_iff,ite_eq_right pending,got,observed,h]
    rfl

theorem whenUnresolved {w c q} (pending : q.pending ≠ [])
    (miss : missingAt w c q = none) (entry fallback es) :
    Flow.resolve w es (finish c entry fallback (some q)) =
      Flow.resolve w es fallback := by
  simp only [finish,List.isEmpty_iff,ite_eq_right pending]
  cases got : Missing.source c q.sources with
  | none => rfl
  | some edges =>
    simp only [observed]
    cases read : ThorShipReads.run w (Missing.first edges) with
    | none => rfl
    | some value =>
      have h : value = none := by simpa [missingAt,got,read] using miss
      rw [h]

-- A failed read with no attributable negative lookup still delegates.
-- An actual missing import is itself a decision, even with no linked
-- program or row analysis. A contradictory call in a type query
-- is also a decision when normal elaboration has no result.
theorem fallback {x p i} (store : Scope.Store x)
    (miss : ∀ n, probe (Physical.effective x) p i n = none)
    (other : ∀ n, rowDecision (Physical.effective x) p i n = none)
    (queries : ∀ q, Discovery.discover (Physical.effective x)
        (requests (context p i)) i.root = some q → q.pending.isEmpty →
        Query.rejection (context p i) q (ThorShipReads.run (Physical.effective x) (bindings q.visited)) = none)
    (unresolved : ∀ q, Discovery.discover (Physical.effective x)
        (requests (context p i)) i.root = some q → q.pending ≠ [] →
        missingAt (Physical.effective x) (context p i) q = none)
    (more : Flow.Source) (es : List Effect) :
    Flow.resolve (Physical.effective x) es (extend more p i) =
      Flow.resolve (Physical.effective x) es (more p i) := by
  unfold extend
  cases first : i.entries.head? with
  | none => rfl
  | some e =>
    by_cases accepted : admits p i = true
    · obtain ⟨q,read⟩ := Discovery.total store (requests (context p i)) i.root
      obtain ⟨n,h⟩ := Discovery.finite (Discovery.reached.mp read).1
      have value := miss n
      simp only [probe,guard,accepted,↓reduceIte,first,pure,bind,Option.bind_some,h] at value
      simp only [accepted,↓reduceIte,Flow.resolve,read,finish]
      split
      · rename_i done
        have clean := other n
        simp only [rowDecision,guard,accepted,↓reduceIte,first,pure,bind,Option.bind_some,h,
          done,value,Option.isNone_none,Bool.and_self] at clean
        rw [observed,value,Query.unknown (queries q read done)]
        exact congrArg (Flow.resolve (Physical.effective x) es)
          (Contracts.Rows.Caller.noVerdict clean (more p i))
      · rename_i openQueue
        have pending : q.pending ≠ [] := by simpa using openQueue
        have unchanged := whenUnresolved pending (unresolved q read pending) e.dir (more p i) es
        rw [finish,ite_eq_right openQueue] at unchanged
        exact unchanged
    · simp [accepted]

theorem persists {w p i n result} (ok : probe w p i n = some result) (extra : Nat) :
    probe w p i (n + extra) = some result := by
  by_cases accepted : admits p i = true
  · cases h : i.entries.head? with
    | none => simp [probe,guard,h,accepted] at ok
    | some e =>
      simp only [probe,guard,accepted,↓reduceIte,h,pure,bind,Option.bind_some] at ok ⊢
      let q := Discovery.after w (requests (context p i)) i.root n
      have done : q.pending = [] := by
        cases eq : q.pending with
        | nil => rfl
        | cons =>
          unfold q at eq
          simp [linked,guard,eq] at ok; contradiction
      rw [Discovery.stable (n := n) rfl (.inl done) extra]
      exact ok
  · simp [probe,guard,accepted] at ok; contradiction

end Production.Standard.Packages
