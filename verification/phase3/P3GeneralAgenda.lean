import P3GeneralPrerequisites

namespace Production.Standard.General.Source.Sequence.Fold.Prerequisites
open PartC
set_option autoImplicit false

variable {cfg : Guards.Settings} {c : Context} {β : Type}

-- Exactly the successful answers of a typed, required computation.
-- Use the existing host and snapshot, including their effect order.
inductive Yields : Guards.Pending cfg c β → β → List Effect → Prop where
  | known (x) : Yields (.known x) x []
  | ask {q : Guards.Call cfg c} {d z vs next x es} :
      policy (profile cfg.command) (Guards.job q) = .execute d →
      Host.Process.result (Guards.job q).process = some z →
      Host.answer d z.reason = some vs → Guards.visible q →
      Yields (next vs (snapshot vs z.final)) x es →
      Yields (.ask q next) x (z.effects ++ es)

theorem resumes {t : Guards.Pending cfg c β} {x es} (done : Yields t x es)
    {α : Type} (k : β → Steps α) (prior) :
    finish (profile cfg.command) (Guards.plug k t) prior =
      finish (profile cfg.command) (k x) (prior ++ es) := by
  induction done generalizing prior with
  | known => simp [Guards.plug]
  | ask run result response usable _ ih =>
    simp only [Guards.plug,finish,run,result,response,resume,Guards.after,usable,ite_true]
    rw [ih,List.append_assoc]

-- One obligation per demanded source occurrence and specialization.
-- The typed right side consumes exactly its reached operands in source
-- order. A selector used by many later labels is a single prior key.
-- A missing derivation is distinct from an explicit invalid term.
structure Task (cfg : Guards.Settings) (c : Context) (β : Type) where
  key : Callee
  path : Catalog.Path
  reads : List (Catalog.Guarded Input)
  term : List (Actual β) → Option (Guards.Pending cfg c (Answer β))

def Established (p : Catalog.Project) (l : Ledger β) (t : Task cfg c β) (es : List Effect) :=
  let n := l.rank t.key
  Catalog.active (flags l n) t.path = some true ∧
  ∃ vs term, operands p l n t.reads = some vs ∧ t.term vs = some term ∧
    Yields term (l.stored t.key) es

-- Any dependency order is allowed. Never use file order as an
-- evaluation order. Nothing is assumed about the value of a pending
-- guard, or about the contents of a future entry in the ledger.
structure Prepared (p : Catalog.Project) (tasks : List (Task cfg c β))
    (l : Ledger β) (effects : Callee → List Effect) : Prop where
  source : Catalog.Complete p (final l) c.source.vocabulary.environment
  unique : (tasks.map Task.key).Nodup
  once : l.order.Nodup
  belongs : ∀ k ∈ l.order, ∃ t ∈ tasks, t.key = k
  exactDomain : ∀ t ∈ tasks,
    Catalog.active (final l) t.path = some (l.order.contains t.key)
  computed : ∀ t ∈ tasks, t.key ∈ l.order → Established p l t (effects t.key)

-- Require and retain exactly the reached label computations. No
-- valuation can admit itself by selecting its own declaring arm.
theorem earlierPath {p : Catalog.Project} {ts : List (Task cfg c β)} {l es}
    (ok : Prepared p ts l es) {t} (inside : t ∈ ts)
    (chosen : Catalog.active (final l) t.path = some true) :
    Catalog.active (flags l (l.rank t.key)) t.path = some true := by
  have existsKey := Option.some.inj ((ok.exactDomain t inside).symm.trans chosen)
  exact (ok.computed t inside (by simpa using existsKey)).1

-- Edges represent needed constant values. Recursive procedures need
-- their declarations and may execute recursively without a value cycle.
def Reads (p : Catalog.Project) (a : Catalog.Answers) (ts : List (Task cfg c β))
    (fromKey toKey : Callee) :=
  ∃ t ∈ ts, t.key = fromKey ∧ Catalog.active a t.path = some true ∧
    Requires p a t.reads toKey

theorem decreases {p : Catalog.Project} {ts : List (Task cfg c β)} {l es x y}
    (ok : Prepared p ts l es) (path : Relation.TransGen (Reads p (final l) ts) x y) :
    l.rank y < l.rank x := by
  have step {i j} (dep : Reads p (final l) ts i j) : l.rank j < l.rank i := by
    obtain ⟨t,inside,rfl,chosen,edge⟩ := dep
    have existsKey := Option.some.inj ((ok.exactDomain t inside).symm.trans chosen)
    obtain ⟨_,_,_,args,_,_⟩ := ok.computed t inside (by simpa using existsKey)
    exact precedes args edge
  induction path with
  | single dep => exact step dep
  | tail _ dep ih => exact Nat.lt_trans (step dep) ih

theorem noCycle {p : Catalog.Project} {ts : List (Task cfg c β)} {l es}
    (ok : Prepared p ts l es) (k : Callee) :
    ¬ Relation.TransGen (Reads p (final l) ts) k k :=
  fun loop => (Nat.lt_irrefl _) (decreases ok loop)

-- Compose established operands with the actual command continuation.
-- The caller receives the answers in the admitted order, and the exact
-- concatenation of reached host effects. There is no independent vote
-- on the guard result at the build, run or vet boundary.
noncomputable def chain {α : Type} : List (Guards.Pending cfg c β) →
    (List β → Steps α) → Steps α
  | [], next => next []
  | t :: rest, next => Guards.plug (fun v => chain rest (fun vs => next (v :: vs))) t

def Original (p : Catalog.Project) (ts : List (Task cfg c β)) (l : Ledger β)
    (k : Callee) (term : Guards.Pending cfg c (Answer β)) :=
  ∃ t ∈ ts, t.key = k ∧ ∃ vs, operands p l (l.rank k) t.reads = some vs ∧ t.term vs = some term

inductive SequenceOf (p : Catalog.Project) (ts : List (Task cfg c β)) (l : Ledger β) :
    List Callee → List (Guards.Pending cfg c (Answer β)) → Prop where
  | nil : SequenceOf p ts l [] []
  | cons {k term ks rest} : Original p ts l k term → SequenceOf p ts l ks rest →
      SequenceOf p ts l (k :: ks) (term :: rest)

theorem joined {p : Catalog.Project} {ts : List (Task cfg c β)} {l es}
    (ok : Prepared p ts l es) {α : Type} :
    ∃ work : List (Guards.Pending cfg c (Answer β)), SequenceOf p ts l l.order work ∧
      ∀ (k : List (Answer β) → Steps α) prior,
        finish (profile cfg.command) (chain work k) prior =
          finish (profile cfg.command) (k (l.order.map l.stored)) (prior ++ l.order.flatMap es) := by
  suffices ∀ ks : List Callee, ks ⊆ l.order →
      ∃ work : List (Guards.Pending cfg c (Answer β)), SequenceOf p ts l ks work ∧
        ∀ (k : List (Answer β) → Steps α) prior,
          finish (profile cfg.command) (chain work k) prior =
            finish (profile cfg.command) (k (ks.map l.stored)) (prior ++ ks.flatMap es) from
    this _ (fun _ h => h)
  intro ks
  induction ks with
  | nil => exact fun _ => ⟨[],.nil,by simp [chain]⟩
  | cons k ks ih =>
    intro subset
    obtain ⟨t,inside,rfl⟩ := ok.belongs k (subset (by simp))
    obtain ⟨_,vs,a,readOk,chosen,done⟩ := ok.computed t inside (subset (by simp))
    obtain ⟨rest,all,more⟩ := ih (fun _ h => subset (List.mem_cons_of_mem _ h))
    refine ⟨a::rest,.cons ⟨t,inside,rfl,vs,readOk,chosen⟩ all,?_⟩
    intro next prior
    rw [chain,resumes done,more]
    simp only [List.map_cons,List.flatMap_cons,List.append_assoc]

end Production.Standard.General.Source.Sequence.Fold.Prerequisites

