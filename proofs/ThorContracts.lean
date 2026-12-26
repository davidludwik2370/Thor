import ThorRegions
import VetCompose
import VetWorkers

/- Check a resolved effect path per input. Alias, borrow and worker
   summaries must include all live origins. An allocation identity is
   distinct from the address used to store it. No disjointness inference
   based on field names, byte offsets or specialization names alone. -/
namespace ThorContracts
open ThorRegions

inductive End where
  | retain
  | release
  | result
  | store (destination : Nat)
  deriving DecidableEq

inductive Permission where
  | read
  | write
  | exclusive
  | consume (guard : Option Bool)
  | take (guard : Option Bool) (destination : Option Nat)
  deriving DecidableEq

def Permission.linear : Permission → Bool
  | .read | .write => false
  | _ => true

def active (guard : Option Bool) (result : Bool) :=
  match guard with
  | none => true
  | some b => b == result

def matchesEnd (result : Bool) (actual : End) : Permission → Bool
  | .consume g => decide (actual = if active g result then .release else .retain)
  | .take g dest => if active g result then
      match dest with
      | some d => decide (actual = .store d)
      | none => decide (actual = .release ∨ actual = .result)
    else decide (actual = .retain)
  | _ => decide (actual = .retain)

-- The endpoints alone cannot grant ownership of an arbitrary full slice.
structure Input where
  v : Ref
  owner : Bool
  others : List Ref
  loans : List (Ref × Bool)
  workers : List VetWorkers.Job

def permits (h : Heap) (a : Input) (p : Permission) :=
  let x := a.v.slot
  let writes := decide (p ≠ .read)
  let whole := a.owner && a.v.base == 0 && a.v.size == (h x).initialized
  header h a.v && (!writes || a.v.writable) &&
    (match p with | .take .. | .consume .. => whole | _ => true) &&
    (!p.linear || a.others.all (fun b => b.slot != x)) &&
    a.loans.all (fun (b,w) => b.slot != x || (!writes && !w)) &&
    VetWorkers.allows x writes a.workers

theorem worker_frame {h a p} (ok : permits h a p) :
    ∀ j ∈ a.workers, j.origin = a.v.slot → j.joined = false →
      j.writes = false ∧ p = .read := by
  simpa using (VetWorkers.allows_iff ..).mp (Bool.and_eq_true_iff.mp ok).2

theorem no_sibling {h a p} (ok : permits h a p) (linear : p.linear) :
    ∀ b ∈ a.others, b.slot ≠ a.v.slot := by
  simp only [permits,Bool.and_eq_true,linear] at ok
  simpa [List.all_eq_true] using ok.1.1.2

def contained (origin returned : Ref) :=
  decide (origin.slot = returned.slot ∧ origin.epoch = returned.epoch ∧
    origin.kind = returned.kind ∧ origin.base ≤ returned.base ∧
    returned.base + returned.size ≤ origin.base + origin.size ∧
    (returned.writable → origin.writable))

theorem returned_view {h a b} (ok : Valid h a) (within : contained a b) :
    Valid h b := by
  simp only [contained,decide_eq_true_eq] at within
  obtain ⟨s,e,k,_,size,w⟩ := within
  unfold Valid
  rw [← s,← e,← k]
  exact ⟨ok.1,ok.2.1,ok.2.2.1,Nat.le_trans size ok.2.2.2.1,
    ok.2.2.2.2.1,fun hb => ok.2.2.2.2.2 (w hb)⟩

-- A trace retains every indexed read/write. Its last event is the one
-- normal exit effect (a release, a move, or retention). An owner returned
-- or installed in a destination is issued a new logical generation.
structure Path where
  accesses : List (Nat × Bool)
  view : Option Ref
  finish : End

def check (h : Heap) (a : Input) (p : Permission) (result : Bool) (path : Path) :=
  permits h a p && matchesEnd result path.finish p &&
  path.accesses.all (fun (i,w) => decide (i < a.v.size) && (!w || decide (p ≠ .read))) &&
  match path.view with
  | none => true
  | some v => decide (path.finish = .retain) && contained a.v v

def after (h : Heap) (x : Nat) : End → Heap
  | .retain => h
  | .release => retire h x
  | .result | .store _ => replace h x (h x)

-- Erased operations no longer consult the annotation. The result records
-- all touched addresses and the post-call heap visible at the boundary.
def erased (h : Heap) (v : Ref) (path : Path) : Option (List (Nat × Nat) × Heap) := do
  let addresses ← path.accesses.mapM fun (i,w) => locate h v i w
  return (addresses, after h v.slot path.finish)

theorem erase {h a p result path} (ok : check h a p result path) :
    erased h a.v path = some (path.accesses.map (fun iw => (a.v.slot,a.v.base+iw.1)),
                                after h a.v.slot path.finish) ∧
    ∀ b, path.view = some b → Valid (after h a.v.slot path.finish) b := by
  simp only [check,permits,Bool.and_eq_true] at ok
  have start := ok.1.1.1.1.1.1.1.1
  have write := ok.1.1.1.1.1.1.1.2
  constructor
  · have touches := ok.1.2
    have addresses : (path.accesses.mapM fun (i,w) => locate h a.v i w) =
        some (path.accesses.map (fun iw => (a.v.slot,a.v.base+iw.1))) := by
      generalize path.accesses = xs at touches ⊢
      induction xs with
      | nil => rfl
      | cons iw rest ih =>
        obtain ⟨i,w⟩ := iw
        simp only [List.all_cons,Bool.and_eq_true] at touches
        have permitted : (!w || a.v.writable) = true := by
          cases w <;> simp_all
        have valid : locate h a.v i w = some (a.v.slot,a.v.base+i) := by
          simp only [locate,start,touches.1.1,permitted, Bool.and_self,ite_true]
        rw [List.mapM_cons, ih touches.2]
        simp [valid]
    simp only [erased,addresses]
    rfl
  · intro b hb
    have post := ok.2
    simp only [hb,Bool.and_eq_true,decide_eq_true_eq] at post
    rw [post.1,after]
    exact returned_view ((header_exact ..).mp start) post.2

theorem conditional {h a result path guard dst}
    (ok : check h a (.take (some guard) (some dst)) result path) :
    (result = guard → path.finish = .store dst ∧
      ¬Valid (after h a.v.slot path.finish) a.v ∧
      Valid (after h a.v.slot path.finish) {a.v with epoch := a.v.epoch+1}) ∧
    (result ≠ guard → path.finish = .retain ∧ after h a.v.slot path.finish = h) := by
  simp only [check,permits,Bool.and_eq_true] at ok
  have start := (header_exact ..).mp ok.1.1.1.1.1.1.1.1
  have endOk := ok.1.1.2
  constructor
  · intro yes
    have eq : path.finish = .store dst := by simpa [matchesEnd,active,yes] using endOk
    rw [eq,after]
    refine ⟨rfl,expires start _,?_⟩
    simp only [Valid,replace,ite_true]
    exact ⟨start.1,congrArg (· + 1) start.2.1,start.2.2⟩
  · intro no
    have eq : path.finish = .retain := by simpa [matchesEnd,active,Ne.symm no] using endOk
    exact ⟨eq,by rw [eq,after]⟩

-- One resolved input/result association. A borrowed return must name
-- this input among its allowed sources. A row handoff requires an empty
-- destination or an available insertion slot, supplied by the caller.
inductive Output where
  | absent
  | borrowed
  | owned
  deriving DecidableEq

def association (output : Output) (available : List Nat) (path : Path) :=
  match path.finish with
  | .store d => decide (d ∈ available ∧ output = Output.absent)
  | .result => decide (output = Output.owned)
  | _ => decide (output = if path.view.isSome then Output.borrowed else Output.absent)

def accepts (h : Heap) (a : Input) (p : Permission) (result : Bool)
    (output : Output) (available : List Nat) (path : Path) :=
  association output available path && check h a p result path

theorem installed {h a g dst r o available path}
    (ok : accepts h a (.take (some g) (some dst)) r o available path) (yes : r = g) :
    dst ∈ available ∧ o = .absent ∧
    erased h a.v path = some (path.accesses.map (fun iw => (a.v.slot,a.v.base+iw.1)),
      replace h a.v.slot (h a.v.slot)) := by
  obtain ⟨link,trace⟩ := Bool.and_eq_true_iff.mp ok
  have eq := ((conditional trace).1 yes).1
  simp only [association,eq,decide_eq_true_eq] at link
  exact ⟨link.1,link.2,by rw [(erase trace).1,eq,after]⟩

-- Named obligations refer to allocation generations, not variable names.
-- 'live' contains just this frame's remaining scratch generations. Actual
-- returned roots are listed in preorder, one per owned result node.
structure Scratch where
  live : List Nat
  named : List Nat
  outgoing : List (Nat × Bool) -- generation and whole-owner authority
  value : ThorStorage.Tree

def Scratch.ids (s : Scratch) := s.outgoing.map Prod.fst

def Scratch.checkExit (s : Scratch) : Bool :=
  decide s.live.Nodup && decide s.ids.Nodup &&
  decide (s.ids.length = ThorStorage.count s.value) &&
  s.outgoing.all (fun (x,whole) => whole && decide (x ∈ s.live)) &&
  s.live.all (fun x => decide (x ∉ s.named ∨ x ∈ s.ids))

def reclaim (s : Scratch) := s.live.filter fun x => decide (x ∉ s.ids)

theorem scratch {s : Scratch} (ok : s.checkExit) (take : Nat → Bool) (first : Nat) :
    let dst := ThorStorage.promote take s.value first
    ThorStorage.flatten dst = s.value ∧ (ThorStorage.roots dst).Nodup ∧
    (ThorStorage.roots dst).length = s.ids.length ∧
    s.ids.Nodup ∧ (∀ row ∈ s.outgoing, row.2 ∧ row.1 ∈ s.live) ∧
    (reclaim s).Nodup ∧ (∀ x ∈ reclaim s, x ∉ s.named ∧ x ∉ s.ids) := by
  simp only [Scratch.checkExit,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨fresh,unique⟩,len⟩,owners⟩,due⟩ := ok
  have rebuilt := ThorStorage.rebuild take s.value first
  refine ⟨rebuilt.1,ThorStorage.distinct ..,by simp [rebuilt.2,len],unique,owners,
          fresh.filter _,?_⟩
  intro x mem
  obtain ⟨existsHere,notSent⟩ := List.mem_filter.mp mem
  have unpaid := of_decide_eq_true notSent
  exact ⟨(due x existsHere).resolve_right unpaid,unpaid⟩

-- A graph key includes the selected declaration, type substitutions,
-- callback target sets and concrete result convention. Each actual
-- target must justify every selected route in that specialization.
theorem specialization {budget g} (admit : VetFn.admitGraph budget g)
    {e} (mem : e ∈ g) {site} (call : site ∈ e.body.links)
    {k} (choice : k ∈ site.targets) :
    ∃ child ∈ g, child.key = k ∧ k.signature = site.signature ∧
    ∀ actions r, VetFn.Route actions r child.body → ∀ c : VetFn.Caller,
      actions.Pre c (VetFn.requires c (VetFn.terminal r)) c.initial 0 ∧
      r.owned = site.signature.owns := by
  have cert := ((VetFn.graph_floor ..).mp admit).2.2
  have compat := ((VetFn.member_safe cert mem).2 site call).2
  obtain ⟨same,d,found,eq⟩ := compat.2.2 k choice
  obtain ⟨shape,safe⟩ := (VetFn.member_safe cert found).1
  refine ⟨d,found,eq,same,?_⟩
  intro actions r route c
  rw [← same,← eq]
  exact VetFn.route_safe route _ shape c (safe c)

-- Induction over finite return derivations. The body must establish a
-- scratch check at every return assuming only the callee postcondition.
-- A finite enumeration of recursion depths does not supply this premise.
def post (_ s : Scratch) : Prop :=
  s.ids.Nodup ∧ ∀ x ∈ reclaim s, x ∉ s.named ∧ x ∉ s.ids

theorem recursive (body : VetOwnership.Relation Scratch → VetOwnership.Relation Scratch)
    (step : ∀ callee : VetOwnership.Relation Scratch,
      (∀ a b, callee a b → post a b) → ∀ a b, body callee a b → b.checkExit)
    (depth : Nat) : ∀ a b, VetOwnership.returnsWithin body depth a b → post a b := by
  apply VetOwnership.recursive_rule
  intro callee ih a b returned
  have exit := scratch (step callee ih a b returned) (fun _ => false) 0
  exact ⟨exit.2.2.2.1,exit.2.2.2.2.2.2⟩

end ThorContracts

/- A small whole-ledger bridge for erased unary contracts. The source and
   target readers tokenize independently. No effect list or call target is
   imported from vet. Restrict the grammar to one closed integer buffer and
   straight-line helpers whose only effects are indexed reads, constant
   stores and an optional final delete. Assume successful make, resolved
   names, checked indices and the usual Odin meaning of these primitives. -/
namespace ThorClause
open ThorRegions ThorContracts

inductive Clause where
  | read | write | exclusive | consume | take

def Clause.perm : Clause → Permission
  | .read => .read
  | .write => .write
  | .exclusive => .exclusive
  | .consume => .consume none
  | .take => .take none none

def Clause.token : Clause → String
  | .read => "read"
  | .write => "write"
  | .exclusive => "exclusive"
  | .consume => "consume"
  | .take => "take"

structure Op where
  index : Nat
  value : Option Nat

def Op.tokens (x : String) (op : Op) :=
  let target := [x,"[",toString op.index,"]"]
  match op.value with
  | none => ["_","="] ++ target ++ [";"]
  | some n => target ++ ["=",toString n,";"]

structure Proc where
  name : String
  arg : String
  clause : Clause
  ops : List Op
  release : Bool

def Proc.body (p : Proc) :=
  [p.name,"::","proc","(",p.arg,":","[","]","int",")","{"] ++
  (p.ops.flatMap (Op.tokens p.arg)) ++
  (if p.release then ["delete","(",p.arg,")",";"] else []) ++ ["}",";"]

def Proc.path (p : Proc) : Path :=
  ⟨p.ops.map (fun op => (op.index,op.value.isSome)),none,
    if p.release then .release else .retain⟩

def Proc.annotation (p : Proc) :=
  ["@","(","contract","=","{",".",p.clause.token,"(",p.arg,")",";","}",")",";"]

structure Unit where
  procs : List Proc
  variableName : String
  size : Nat
  calls : List String

def tokens (u : Unit) (dst : Bool) :=
  ["package","main",";"] ++
    (u.procs.flatMap fun p => (if dst then [] else p.annotation) ++ p.body) ++
    ["main","::","proc","(",")","{",u.variableName,":=","make","(","[","]","int",",",
      toString u.size,")",";"] ++
    (u.calls.flatMap fun f => [f,"(",u.variableName,")",";"]) ++ ["}",";"] ++
    (if dst then ["import","__meta","\"base:intrinsics\"",";"] else [])

def buffer (n : Nat) : Ref := ⟨0,0,.scalar 0,0,n,true⟩
def initial (n : Nat) : Heap := fun i => ⟨0,.scalar 0,n,n,i == 0,true⟩

def checkCalls (ps : List Proc) (v : Ref) : Heap → List String → Bool
  | h, [] => !(h v.slot).live
  | h, f::rest => match ps.find? (fun p => p.name == f) with
    | none => false
    | some p =>
      accepts h ⟨v,true,[],[],[]⟩ p.clause.perm true .absent [] p.path &&
      checkCalls ps v (after h v.slot p.path.finish) rest

abbrev Trace := List (List (Nat × Nat) × List (Option Nat) × End)

-- The Odin path does not inspect the annotation. Retain payloads as
-- well as addresses so a write of the wrong value cannot go unnoticed.
def observe (ps : List Proc) (v : Ref) : Heap → List String → Option Trace
  | h, [] => if (h v.slot).live then none else some []
  | h, f::rest => do
    let p ← ps.find? (fun p => p.name == f)
    let (places,t) ← erased h v p.path
    return (places,p.ops.map Op.value,p.path.finish) :: (← observe ps v t rest)

def expected (ps : List Proc) (v : Ref) : List String → Option Trace
  | [] => some []
  | f::rest => do
    let p ← ps.find? (fun p => p.name == f)
    return (p.ops.map (fun op => (v.slot,v.base+op.index)),p.ops.map Op.value,
      p.path.finish) :: (← expected ps v rest)

theorem simulation (ps v h calls) (ok : checkCalls ps v h calls) :
    ∃ trace, expected ps v calls = some trace ∧ observe ps v h calls = some trace := by
  induction calls generalizing h with
  | nil =>
    simp only [checkCalls,Bool.not_eq_true'] at ok
    exact ⟨[],rfl,by simp [observe,ok]⟩
  | cons f rest ih =>
    cases lookup : ps.find? (fun p => p.name == f) with
    | none => simp [checkCalls,lookup] at ok
    | some p =>
      simp only [checkCalls,lookup,Bool.and_eq_true] at ok
      obtain ⟨trace,source,target⟩ := ih _ ok.2
      have effect := (erase (Bool.and_eq_true_iff.mp ok.1).2).1
      refine ⟨(p.ops.map (fun op => (v.slot,v.base+op.index)),
        p.ops.map Op.value,p.path.finish)::trace,?_,?_⟩
      · simp [expected,lookup,source]
      · dsimp only at effect
        simp only [observe,lookup,Option.bind_eq_bind,Option.bind,effect,target,Option.pure_def]
        simp [Proc.path,Function.comp_def]

-- Do not let a local spelling stand in for a builtin used by this grammar.
def reserved (s : String) :=
  ["main","make","delete","int","_","__meta"].contains s

def accepted (src dst : List String) (u : Unit) :=
  let names := u.procs.map Proc.name
  decide names.Nodup && !names.contains u.variableName && !reserved u.variableName &&
  u.procs.all (fun p => !reserved p.name && !reserved p.arg && u.calls.contains p.name &&
    p.ops.all (fun op => decide (op.value.getD 0 < 2^31))) &&
  decide (0 < u.size ∧ u.size < 2^31) &&
  decide (src = tokens u false) && decide (dst = tokens u true) &&
  checkCalls u.procs (buffer u.size) (initial u.size) u.calls

theorem replay {src dst u} (ok : accepted src dst u) :
    src = tokens u false ∧ dst = tokens u true ∧
    ∃ trace, expected u.procs (buffer u.size) u.calls = some trace ∧
      observe u.procs (buffer u.size) (initial u.size) u.calls = some trace := by
  simp only [accepted,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1.1.2,ok.1.2,simulation _ _ _ _ ok.2⟩
end ThorClause
