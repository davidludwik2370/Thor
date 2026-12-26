import P3GeneralCallDepth
import P3GeneralCommandLink

namespace Production.Standard.General.Agreement.Activation.Stack
open PartC Control History Lifetime
set_option autoImplicit false
variable {α : Type} {p : Project α}

structure SiteOf where
  declaration : Callee
  id : Key
  outer : Nat

-- Only the projection of typed data is supplied. Entry, return, start
-- set and the argument and result packs come from the control machine.
structure Data (p : Project α) where
  paths : Resolve p.machine
  inputs : Callee → List α → Heap → Heap → List Argument
  outputs : Callee → List α → Heap → List (Contracts.Component × AccessPath)
  flag : Callee → List α → Option (Callee × String × Nat × Bool)

def start (x : SiteOf) : State α → Option Key
  | ⟨.call target useSite _,fs,n⟩ =>
    if target = x.declaration ∧ depth fs = x.outer then some ⟨useSite,n⟩ else none
  | _ => none

def args : Term α → List α
  | .call _ _ vs => vs
  | _ => []

def scope (data : Data p) (x : SiteOf) : Scope p.machine where
  paths := data.paths
  starts := Flow.Entry p.machine
  entered q := start (α := α) x q.2
  returned q := (exiting (α := α) x.outer q.2).map fun _ => x.id
  inputs q t := data.inputs x.declaration (args (α := α) q.2.current) q.1 t.1
  outputs t := data.outputs x.declaration ((exiting (α := α) x.outer t.2).getD []) t.1
  flag t := (exiting (α := α) x.outer t.2).bind (data.flag x.declaration)

variable {data : Data p} {x : SiteOf}
variable {q t k : Flow.Config p.machine} {xs ys : List Row}

theorem callee (run : Run (scope data x) x.id q t k xs ys) :
    ∃ vs fs, q = config p q.1 (.call x.declaration x.id.call vs) fs x.id.serial ∧
      depth fs = x.outer := by
  have begins : start (α := α) x q.2 = some x.id := run.entry
  rcases q with ⟨h,s⟩
  change State α at s
  obtain ⟨term,stack,n⟩ := s
  cases term <;> simp [start] at begins
  case call target atUse actual =>
    obtain ⟨⟨rfl,d⟩,eq⟩ := begins
    exact ⟨actual,stack,by rw [← eq]; rfl,d⟩

theorem returned (run : Run (scope data x) x.id q t k xs ys) :
    ∃ vs, exiting (α := α) x.outer t.2 = some vs ∧
      depth (α := α) t.2.stack = x.outer+1 ∧
      (observe (scope data x) x.id q t xs ys).outputs = data.outputs x.declaration vs t.1 ∧
      (observe (scope data x) x.id q t xs ys).flag = result x.id (data.flag x.declaration vs) := by
  have hit := (endpoints run).1
  change ((exiting (α := α) x.outer t.2).map fun _ => x.id) = some x.id at hit
  obtain ⟨vs,found,_⟩ := Option.map_eq_some_iff.mp hit
  have fact := (pop p (term := t.2.current) (fs := t.2.stack) (n := t.2.serial) found).1
  exact ⟨vs,found,fact,by simp [observe,scope,found],by simp [observe,scope,found]⟩

-- Starting at the call instruction ensures an actual table lookup and
-- one real transition into its body. An unresolved call cannot produce
-- a normal-return witness.
theorem entered (run : Run (scope data x) x.id q t k xs ys) :
    ∃ body args fs first rest,
      p.table x.declaration = some body ∧ depth fs = x.outer ∧
      q = config p q.1 (.call x.declaration x.id.call args) fs x.id.serial ∧
      xs = first :: rest ∧
      Until data.paths (fun u => (scope data x).returned u = some x.id)
        (config p q.1 (body x.id.call args x.id.serial) (.caller::fs) (x.id.serial+1)) rest t := by
  obtain ⟨args,fs,eq,d⟩ := callee run
  have path := run.body
  rw [eq] at path
  cases path with
  | stop bad => contradiction
  | step _ trial _ tail =>
    obtain ⟨choice,trial⟩ := trial
    simp only [config,Project.machine,step] at trial
    cases found : p.table x.declaration with
    | none => rw [found] at trial; contradiction
    | some body =>
      rw [found] at trial
      cases trial
      exact ⟨body,args,fs,_,_,rfl,d,eq,rfl,tail⟩

-- For every length on this path, split it into the actual prefix and
-- remaining suffix at an intermediate state above the caller.
theorem suspended {tail}
    (nested : x.outer < depth (α := α) q.2.stack)
    (trace : Until data.paths (fun u => (scope data x).returned u = some x.id) q tail k)
    (n : Nat) (length : n ≤ tail.length) :
    ∃ u, Segment data.paths q (tail.take n) u ∧
      x.outer < depth (α := α) u.2.stack ∧
      Until data.paths (fun v => (scope data x).returned v = some x.id) u (tail.drop n) k := by
  induction trace generalizing n with
  | stop done =>
    have zero : n = 0 := Nat.eq_zero_of_le_zero length
    subst n
    exact ⟨_,.done _,nested,.stop done⟩
  | @step q e rest k miss trial legal later ih =>
    cases n with
    | zero => exact ⟨_,.done _,nested,.step miss trial legal later⟩
    | succ n =>
      have no : exiting (α := α) x.outer q.2 = none := by
        cases he : exiting (α := α) x.outer q.2 with
        | none => rfl
        | some vs => exact (miss (by simp [scope,he])).elim
      obtain ⟨u,pre,above,post⟩ := ih (inside nested no trial) n (Nat.le_of_succ_le_succ length)
      exact ⟨u,.more trial legal pre,above,post⟩

-- In particular, the common runtime cannot use a separate initial set
-- for this proof and for vet.
theorem following {log} {rt : Source.Sequence.Runtime α}
    {label : Data (Source.Sequence.selected rt)}
    {a b c : Flow.Config (Source.Sequence.selected rt).machine}
    (r : Run (scope label x) x.id a b c xs ys) {op access}
    (safe : Vetting.Safe (Source.Sequence.semantics rt log).memory)
    (tried : Flow.Tried (Source.Sequence.selected rt).machine c op)
    (found : op.access = some access) :
    Vetting.legal c.1 access := by
  have eq : Source.Sequence.selected rt = Source.Sequence.evaluated rt :=
    Source.agreeAll rt.ready rt.project
  have ok : Vetting.Safe (Flow.memory (Source.Sequence.selected rt).machine) := by
    rw [eq]
    exact safe
  exact attempted r ok tried found

end Production.Standard.General.Agreement.Activation.Stack
