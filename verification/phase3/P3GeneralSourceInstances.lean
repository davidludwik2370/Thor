import P3GeneralSourceGraph

namespace Production.Standard.General.Source.Raw.Body
open PartC (Callee Site)
open Sequence.Fold
set_option autoImplicit false

-- An application requests an instance. Its successor requests come
-- from checking that body, never from enumerating type combinations.
abbrev Instances (s : Universe) (cmd : Argv.Command) := List (Direct × Routine s cmd)
variable {s : Universe} {cmd : Argv.Command} {a : Catalog.Answers}

-- The checking graph includes specializations selected exclusively
-- for type formation. The activation graph still uses r.targets.
def Routine.considered (r : Routine s cmd) : List Direct :=
  r.targets ++ r.occurrences.flatMap fun u =>
    if u.typeOnly then u.operand.targets ++ u.request.toList else []

def Routine.headerNotes (r : Routine s cmd) : List Types.Mention :=
  r.considered.flatMap Direct.headerNotes

def Routine.required (r : Routine s cmd) :=
  r.considered ++ r.headerNotes.filterMap (·.request)

theorem Routine.requiresCall {r : Routine s cmd} {e} (call : e ∈ r.targets) :
    e ∈ r.required := List.mem_append_left _ (List.mem_append_left _ call)

theorem Routine.requiresQuery {r : Routine s cmd} {u : Use} {e}
    (site : u ∈ r.occurrences) (query : u.typeOnly)
    (used : e ∈ u.operand.targets ∨ u.request = some e) :
    e ∈ r.required := by
  apply List.mem_append_left
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨u,site,?_⟩
  simpa [query] using used

theorem Routine.requiresHeader {r : Routine s cmd} {m : Types.Mention} {e}
    (seen : m ∈ r.headerNotes) (selected : m.request = some e) :
    e ∈ r.required :=
  List.mem_append_right _ (List.mem_filterMap.mpr ⟨m,seen,selected⟩)

def requests (seed : List Direct) (xs : Instances s cmd) :=
  (seed ++ xs.flatMap (fun x => x.2.required)).filter (·.selection.isSome)

def frontier (seed : List Direct) (xs : Instances s cmd) :=
  ((requests seed xs).filter fun e =>
    !(xs.any (fun x => x.1.head.key == e.head.key))).eraseDupsBy
      (fun e f => e.head.key == f.head.key)

-- Evaluate equality on the bindings and interfaces themselves,
-- including permissions and result binders. A label collision cannot
-- supply a different procedure or coalesce distinct choices.
def inputs (h : Linking.Head Ground) := h.inputs.map fun p => (p.name,p.binder,p.param)
def headerOutputs (h : Linking.Head Ground) := h.outputs.map fun p => (p.type,p.binder)

def agreesWith (e f : Direct) :=
  e.head.key == f.head.key && e.selection == f.selection &&
    e.head.pureFn == f.head.pureFn && e.head.convention == f.head.convention &&
    inputs e.head == inputs f.head && headerOutputs e.head == headerOutputs f.head

def covers (seed : List Direct) (xs : Instances s cmd) :=
  (xs.map (·.1.head.key)).Nodup ∧
    ((requests seed xs).all fun e => xs.any fun x => agreesWith e x.1) = true

def step (a : Catalog.Answers) (seed : List Direct) (xs : Instances s cmd) :
    Option (Option (Instances s cmd)) := do
  let todo := frontier seed xs
  if todo.isEmpty then
    guard ((xs.map (·.1.head.key)).Nodup &&
      (requests seed xs).all fun e => xs.any fun x => agreesWith e x.1)
    return none
  let rs ← todo.mapM fun e => do return (e,← specialized s a cmd e)
  return some (xs ++ rs)

-- The general judgment quantifies over finite derivations of any
-- height. Exhaustion in a particular computation supplies no answer.
def sweep (a : Catalog.Answers) (seed : List Direct) :
    Nat → Instances s cmd → Option (Instances s cmd)
  | 0,_ => none
  | n+1,xs => do
    let some next ← step a seed xs | return xs
    sweep a seed n next

def Generated (a : Catalog.Answers) (seed : List Direct) (out : Instances s cmd) :=
  ∃ n, sweep a seed n [] = some out

theorem stable {seed n start} {out : Instances s cmd}
    (ok : sweep a seed n start = some out) (m : Nat) :
    sweep a seed (n+m) start = some out := by
  induction n generalizing start with
  | zero => contradiction
  | succ n ih =>
    rw [Nat.succ_add]
    cases h : step a seed start with
    | none => simp [sweep,h] at ok
    | some y =>
      cases y with
      | none => simpa only [sweep,h,bind,Option.bind,Option.pure_def] using ok
      | some next =>
        simp only [sweep,h,bind,Option.bind] at ok ⊢
        exact ih ok

theorem uniqueInstances {seed} {left right : Instances s cmd}
    (x : Generated a seed left) (y : Generated a seed right) : left = right := by
  obtain ⟨n,h⟩ := x
  obtain ⟨m,g⟩ := y
  have a1 := stable h m
  rw [Nat.add_comm] at a1
  exact Option.some.inj (a1.symm.trans (stable g n))

def genuine (a : Catalog.Answers) (xs : Instances s cmd) :=
  ∀ x ∈ xs, specialized s a cmd x.1 = some x.2

private theorem made {es : List Direct} {rs : Instances s cmd}
    (ok : es.mapM (fun e => do return (e,← specialized s a cmd e)) = some rs) :
    genuine a rs := by
  induction es generalizing rs with
  | nil => cases ok; simp [genuine]
  | cons e es ih =>
    simp only [List.mapM_cons,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,⟨x,hit,rfl⟩,ys,rest,rfl⟩ := ok
    intro y mem
    rcases List.mem_cons.mp mem with rfl|inside
    · exact hit
    · exact ih rest y inside

theorem checked {seed n} {xs out : Instances s cmd}
    (ok : sweep a seed n xs = some out) (prior : genuine a xs) :
    genuine a out ∧ covers seed out := by
  induction n generalizing xs with
  | zero => contradiction
  | succ n ih =>
    simp only [sweep,step,bind,Option.bind_eq_some_iff,Option.pure_def] at ok
    obtain ⟨q,hit,finish⟩ := ok
    split at hit
    · simp only [Option.bind_eq_some_iff,Option.some.injEq] at hit
      obtain ⟨_,closed,rfl⟩ := hit
      cases finish
      exact ⟨prior,by simpa [guard,covers] using closed⟩
    · simp only [Option.bind_eq_some_iff,Option.some.injEq] at hit
      obtain ⟨more,added,rfl⟩ := hit
      refine ih finish ?_
      intro y mem
      rcases List.mem_append.mp mem with l|r
      · exact prior y l
      · exact made added y r

theorem agreesAt {seed} {out : Instances s cmd}
    (ok : Generated a seed out) {e} (use : e ∈ requests seed out) :
    ∃ x ∈ out, specialized s a cmd x.1 = some x.2 ∧ x.2.key = e.head.key ∧
      x.1.selection = e.selection ∧ inputs x.2.proc.head = inputs e.head ∧
      headerOutputs x.2.proc.head = headerOutputs e.head := by
  obtain ⟨_,ok⟩ := ok
  obtain ⟨formed,_,all⟩ := checked ok (by simp [genuine])
  obtain ⟨x,mem,same⟩ := List.any_eq_true.mp (List.all_eq_true.mp all e use)
  have origin := formed x mem
  simp only [agreesWith,Bool.and_eq_true,beq_iff_eq] at same
  refine ⟨x,mem,origin,?_⟩
  rw [Routine.key,(specializedOrigin origin).1]
  exact ⟨same.1.1.1.1.1.symm,same.1.1.1.1.2.symm,same.1.2.symm,same.2.symm⟩

theorem immutableWrite {c env t e}
    (hit : (assignment c env t).run = some (.error (.inl e))) :
    ∃ xs x op k, group t "lhs" = some xs ∧ x ∈ xs ∧ Opt.plainBlank x = false ∧
      expression c env x = some op ∧ storageRoot op = some k ∧ k ∈ env.frozen ∧
      e = ⟨"check","binding-immutable",site c.unit x,[k.1]⟩ := by
  have h := denial.mp hit
  simp only [forbidden,bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,xs,lhs,found⟩ := h
  obtain ⟨pre,x,post,eq,why,_⟩ := List.findSome?_eq_some_iff.mp found
  simp only [frozenAt,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at why
  obtain ⟨_,blank,op,value,k,root,_,locked,rfl⟩ := why
  exact ⟨_,_,_,_,lhs,by rw [eq]; simp,by simpa [guard] using blank,
    value,root,by simpa [guard] using locked,rfl⟩

-- Repeat an unsuccessful application at precisely its selected
-- signature. Unavailable bodies and type-selection gaps stay open.
def applicationError (s : Universe) (a : Catalog.Answers) (cmd : Argv.Command)
    (edge : Direct) : Option Cause := do
  let x ← edge.selection
  guard (x.substitution == some edge.head.key.2)
  let d ← declared s a edge.head.key.1
  let (sig,_) ← d.routine
  guard (applicable s a sig edge.head x)
  let .error (.inl e) ← (elaborate ⟨s,a,cmd,d.unit,edge.head⟩ d (some x)).run | none
  return e

theorem selectedError {edge e} (hit : applicationError s a cmd edge = some e) :
    ∃ x d, edge.selection = some x ∧ x.substitution = some edge.head.key.2 ∧
      declared s a edge.head.key.1 = some d ∧
      (elaborate ⟨s,a,cmd,d.unit,edge.head⟩ d (some x)).run = some (.error (.inl e)) := by
  simp only [applicationError,bind,Option.bind_eq_some_iff] at hit
  obtain ⟨x,sel,_,same,d,chosen,⟨_,_⟩,_,_,_,r,err,rest⟩ := hit
  cases r with
  | ok => contradiction
  | error stop =>
    cases stop with
    | inr => contradiction
    | inl cause =>
      cases rest
      exact ⟨x,d,sel,by simpa [guard] using same,chosen,err⟩

def failedAt (a : Catalog.Answers) (seed : List Direct) :
    Nat → Instances s cmd → Option Cause
  | 0,_ => none
  | n+1,xs =>
    match step a seed xs with
    | none => (frontier seed xs).findSome? (applicationError s a cmd)
    | some none => none
    | some (some next) => failedAt a seed n next

-- An exhausted sweep never supplies an error. The failing instance
-- must be requested by the active graph, after genuinely checked steps.
theorem reachedError {seed n xs e} (hit : failedAt (s := s) (cmd := cmd) a seed n xs = some e)
    (prior : genuine a xs) :
    ∃ (ys : Instances s cmd) (edge : Direct), genuine a ys ∧ step a seed ys = none ∧ edge ∈ frontier seed ys ∧
      applicationError s a cmd edge = some e := by
  induction n generalizing xs with
  | zero => contradiction
  | succ n ih =>
    rw [failedAt] at hit
    cases h : step a seed xs with
    | none =>
      rw [h] at hit
      obtain ⟨pre,edge,post,eq,err,_⟩ := List.findSome?_eq_some_iff.mp hit
      exact ⟨xs,edge,prior,h,by rw [eq]; simp,err⟩
    | some result =>
      rw [h] at hit
      cases result with
      | none => contradiction
      | some ys =>
        apply ih hit
        dsimp only [step] at h
        split at h
        · simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
          obtain ⟨_,_,h⟩ := h
          contradiction
        · simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
          obtain ⟨more,added,rfl⟩ := h
          intro y mem
          rcases List.mem_append.mp mem with l|r
          · exact prior y l
          · exact made added y r

theorem noCompletion {seed n xs e} (hit : failedAt (s := s) (cmd := cmd) a seed n xs = some e) :
    ∀ m, sweep a seed m xs = none := by
  induction n generalizing xs with
  | zero => contradiction
  | succ n ih =>
    intro m
    cases m with
    | zero => rfl
    | succ m =>
      rw [failedAt] at hit
      rw [sweep]
      cases h : step a seed xs with
      | none => rfl
      | some result =>
        rw [h] at hit
        cases result with
        | none => contradiction
        | some ys => exact ih hit m

end Production.Standard.General.Source.Raw.Body
