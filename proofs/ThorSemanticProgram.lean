import ThorSemanticContract
import ThorSemanticLayout

/- A query is a procedure declaration or a call in a particular block,
   never a supplied safety verdict. Separate unsupported requests from
   successful checks and mandatory rejections. -/
namespace ThorSemanticProgram
open ThorSemanticSites
open ThorSemanticEffects (Code paths context)
open ThorSemanticContract (decideCall)
open ThorFrontResolve (edge ids)
open ThorPermitFlow (Op Issue)
open ThorPermitContract (Exit)

inductive Phase where
  | permission | ownership | contract | caller
  deriving Repr, DecidableEq

abbrev Diagnostic := Phase × Issue
abbrev Verdict := Except Diagnostic Unit

def heap (s : ThorPermitOwners.State) : ThorRegions.Heap := fun i =>
  match s.live.find? (fun b => b.owner.slot == i) with
  | none => ⟨0,.bytes,0,0,false,false⟩
  | some b => ⟨b.owner.epoch,b.owner.kind,b.data.length,b.data.length,true,b.owner.writable⟩

def prior (f : File) (n : Nat) : Option Op := do
  let code ← ThorSemanticEffects.parse f false (f.w.length+1) n
  match code with
  | .acquire x none | .now x => some x
  | _ => none

-- Locate the controlling call, not an arbitrary descendant of its test.
def branchCall (f : File) (i : Nat) : Option (Nat × Bool) := do
  if kind f i == "ExpressionStatement" then return (← edge f.l i "expr",false)
  guard (kind f i == "If" && (edge f.l i "init").isNone)
  let cond ← edge f.l i "cond"
  if kind f cond == "Unary" && op f cond == "!" then return (← edge f.l cond "expr",true)
  return (cond,false)

def post (f : File) (i : Nat) : Option Code := do
  if kind f i == "Assignment" && op f i == "=" then
    let [lhs] ← group f i "lhs" | none
    guard (kind f lhs == "Ident" && name f lhs == "_")
    let [v] ← group f i "rhs" | none
    return .now (← ThorSemanticEffects.access f v false)
  ThorSemanticEffects.parse f false (f.w.length+1) i

def continuation (f : File) (stmt : Nat) (neg : Bool) (tail : List Nat)
    (z : Exit) : Option (List Code) := do
  let rest ← tail.mapM (post f)
  if kind f stmt == "ExpressionStatement" then return rest
  let key := if z.status != neg then "body" else "else"
  let some block := edge f.l stmt key | if key == "else" then some rest else none
  guard (kind f block == "Block")
  return .seq (← (children f block).mapM (post f)) :: rest

def releaseOps (f : File) (call : Nat) (z : Exit) : List Op :=
  z.args.filterMap fun x =>
    if x.finish == .release then some ⟨site f call,.localOp (.drop (.ticket x.ref))⟩ else none

def follow (f : File) (stmt call : Nat) (neg : Bool) (tail : List Nat)
    (ops : List Op) (z : Exit) : Option (List ThorPermitFlow.Path) := do
  let after ← continuation f stmt neg tail z
  let normal := ThorPermitFlow.Path.leave (site f call) ⟨false,[],[]⟩
  let ps ← paths (f.w.length+1) after [] [] [some normal]
  return (← ps.mapM id).map (ThorSemanticEffects.before (ops ++ releaseOps f call z))

-- Caller errors point to the consumed argument. The effect machine also
-- keeps the larger operation as the original site.
def callerIssue (f : File) (e : Issue) : Issue := Id.run do
  if e.reason == .expired then
    let some i := (List.range f.w.length).find? fun i =>
      kind f i == "Index" && site f i == e.site | return e
    let some arg := edge f.l i "expr" | return e
    return {e with site := site f arg}
  if e.reason != .owned then return e
  let some i := (List.range f.w.length).find? fun i =>
    kind f i == "Call" && site f i == e.site &&
      (edge f.l i "callee").any (fun k => builtin f k "delete") | return e
  let some [arg] := group f i "args" | return e
  return {e with site := site f arg}

def callerContext : ThorPermitFlow.Context := {context false with pureFn := false}

-- An ordinary proc can have unrelated outstanding storage. Each owner
-- involved in the transfer, however, must leave the caller on both
-- outcomes. This projection supports a release as the final disposition.
def discharged (zs : List Exit) (p : ThorPermitFlow.Path) : Bool :=
  if (ThorPermitFlow.normal p).isNone then true else
  (ThorPermitFlow.run {} (ThorPermitFlow.schedule p [])).any fun g =>
    zs.all fun z => z.args.all fun x =>
      g.stock.live.all fun b => b.owner.slot != x.ref.slot

theorem dischargedOnReturn {zs p} (ok : discharged zs p) {s out}
    (normal : ThorPermitFlow.normal p = some (s,out)) :
    ∃ g, ThorPermitFlow.run {} (ThorPermitFlow.schedule p []) = some g ∧
      ∀ z ∈ zs, ∀ x ∈ z.args, ∀ b ∈ g.stock.live, b.owner.slot ≠ x.ref.slot := by
  simpa [discharged,normal,Option.any_eq_true,List.all_eq_true] using ok

def argumentIssue (f : File) (call : Nat) (h : ThorRegions.Heap) (e : Issue) : Diagnostic := Id.run do
  if e.site != site f call then return (.contract,e)
  let some args := group f call "args" | return (.caller,e)
  let some arg := args.find? (fun i => (ThorSemanticEffects.resolved f i).any fun v =>
    !(h (ThorSemanticEffects.refOf v).slot).live) | return (.caller,e)
  return (.caller,⟨site f arg,e.site,.expired⟩)

-- The input stock comes only from the preceding statements in this
-- caller. Reading a later initializer to justify an earlier call is invalid.
def caller (f : File) (stmt : Nat) : Option Verdict := do
  let block ← f.w[stmt]?.bind (·.parent)
  guard (kind f block == "Block")
  let xs := children f block
  let n := xs.idxOf stmt
  guard (xs[n]? == some stmt)
  let ops ← (xs.take n).mapM (prior f)
  let (call,neg) ← branchCall f stmt
  let (d,_) ← target f (← edge f.l call "callee")
  let state := ThorPermitFlow.check callerContext {} ops
  match state with
  | .error e => return .error (.caller,callerIssue f e)
  | .ok before =>
    match ← decideCall f d call (heap before.stock) {} with
    | .error e => return .error (argumentIssue f call (heap before.stock) e)
    | .ok zs =>
      let tails ← zs.mapM (follow f stmt call neg (xs.drop (n+1)) ops)
      match ThorSemanticEffects.decidePaths callerContext tails.flatten with
      | some e => return .error (.caller,callerIssue f e)
      | none =>
        if tails.flatten.all (discharged zs) then return .ok ()
        return .error (.caller,⟨site f call,site f call,.outstanding⟩)

inductive Query where
  | writes
  | pureBody (procedure : Nat)
  | implementation (declaration : Nat)
  | reference (useSite : Nat)
  | transfer (statement : Nat)
  deriving Repr, DecidableEq

-- Local projections have no package or configuration parameters.
-- A dependent name must first be resolved by the project reader.
def independent (f : File) :=
  !f.w.any (fun r => ["When","Import","ImportBlock","ForeignBlock"].contains r.kind)

def marked (f : File) (d : Nat) : Bool :=
  ((group f d "attributes").getD []).any fun a =>
    ((group f a "elems").getD []).any fun e =>
      (edge f.l e "field").any fun k => name f k == "contract"

def required (f : File) (i : Nat) : List Query :=
  if kind f i == "Procedure" && (bytesAt f i).take 2 == ThorInput.word "fn" then [.pureBody i]
  else if marked f i then [.implementation i]
  else if (target f i).any (fun (d,x) => x != i && marked f d) then [.reference i]
  else []

def requests (f : File) : List Query :=
  .writes :: (List.range f.w.length).flatMap (required f)

-- A use of an explicitly contracted procedure cannot silently turn into
-- a value or alias that the direct call projection never checked.
def controlling (f : File) (i : Nat) : Option Nat := do
  let c ← f.w[i]?.bind (·.parent)
  guard (kind f c == "Call" && edge f.l c "callee" == some i)
  let p ← f.w[c]?.bind (·.parent)
  let stmt ← if kind f p == "Unary" then f.w[p]?.bind (·.parent) else some p
  let (k,_) ← branchCall f stmt
  guard (k == c)
  let block ← f.w[stmt]?.bind (·.parent)
  let proc ← f.w[block]?.bind (·.parent)
  guard (kind f proc == "Procedure" && edge f.l proc "body" == some block)
  return stmt

def implementation (f : File) (d : Nat) : Option Verdict := do
  let s ← ThorSemanticContract.read f d
  let ps ← ThorSemanticContract.exits f s
  if ps.all (ThorSemanticContract.implements s) then return .ok ()
  return .error (.contract,⟨site f s.mark,site f s.mark,.contract⟩)

theorem implemented {f d} (ok : implementation f d = some (.ok ())) :
    ∃ s ps, ThorSemanticContract.read f d = some s ∧ ThorSemanticContract.exits f s = some ps ∧
      ∀ p ∈ ps, ThorSemanticContract.implements s p := by
  simp [implementation, Option.bind_eq_some_iff] at ok
  obtain ⟨s,read,ps,exits,h⟩ := ok
  exact ⟨s,ps,read,exits,h⟩

def selected (f : File) : Query → Option Verdict
  | .writes => some (match directError f with
    | none => .ok ()
    | some e => .error (.permission,e))
  | .transfer i => caller f i
  | .implementation d => implementation f d
  | .reference i => controlling f i >>= caller f
  | .pureBody i => do
    let (c,ps) ← ThorSemanticEffects.project f i
    match ThorSemanticEffects.decidePaths c ps with
    | some e => return .error (.ownership,e)
    | none => return .ok ()

def inspect (f : File) (q : Query) := if independent f then selected f q else none

def check (name bytes q) := openFile name bytes >>= fun f => inspect f q

def review (f : File) : List Query → Option Verdict
  | [] => some (.ok ())
  | q::qs => do
    match ← selected f q with
    | .error e => some (.error e)
    | .ok () => review f qs

theorem complete (f qs) : review f qs = some (.ok ()) ↔
    ∀ q ∈ qs, selected f q = some (.ok ()) := by
  induction qs with
  | nil => simp [review]
  | cons q qs ih =>
    cases h : selected f q with
    | none => simp [review,h]
    | some v => cases v <;> simp [review,h,ih]

def scan (name : String) (bytes : List Nat) : Option Verdict := do
  let f ← openFile name bytes
  guard (independent f)
  review f (requests f)

theorem reviewed {name bytes} (ok : scan name bytes = some (.ok ())) :
    ∃ f, openFile name bytes = some f ∧ independent f ∧ directError f = none ∧
      ∀ i < f.w.length, ∀ q ∈ required f i, check name bytes q = some (.ok ()) := by
  simp [scan,guard,Option.bind_eq_some_iff,complete] at ok
  obtain ⟨f,read,ready,all⟩ := ok
  have writes := all .writes (by simp [requests])
  refine ⟨f,read,ready,?_,?_⟩
  · cases h : directError f <;> simp [selected,h] at writes ⊢
  · intro i lt q req
    have found := all q (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr lt,req⟩))
    simp [check,read,inspect,ready,found]

def gate {α : Type} (name : String) (bytes : List Nat) (q : Query) (emit : File → α) : Option (Except Diagnostic α) := do
  let f ← openFile name bytes
  match ← inspect f q with
  | .error e => return .error e
  | .ok () => return .ok (emit f)

theorem mandatory {name bytes q e} (reject : check name bytes q = some (.error e))
    {α : Type} (emit : File → α) :
    gate name bytes q emit = some (.error e) ∧ ∀ a, gate name bytes q emit ≠ some (.ok a) := by
  obtain ⟨f,read,err⟩ := Option.bind_eq_some_iff.mp reject
  simp [gate,read,err]

theorem outside {name bytes q} (skip : check name bytes q = none) {α : Type}
    (emit : File → α) : gate name bytes q emit = none := by
  cases h : openFile name bytes with
  | none => simp [gate,h]
  | some f => simp [check,h] at skip; simp [gate,h,skip]

theorem permitted {name bytes i} (ok : check name bytes (.pureBody i) = some (.ok ())) :
    ∃ f c ps, openFile name bytes = some f ∧ ThorSemanticEffects.project f i = some (c,ps) ∧
      ps ≠ [] ∧ ∀ p ∈ ps, ThorPermitFlow.Legal c p := by
  obtain ⟨f,read,body⟩ := Option.bind_eq_some_iff.mp ok
  unfold inspect at body
  split at body <;> try contradiction
  obtain ⟨⟨c,ps⟩,built,done⟩ := Option.bind_eq_some_iff.mp body
  cases found : ThorSemanticEffects.decidePaths c ps with
  | none => exact ⟨f,c,ps,read,built,(ThorSemanticEffects.allExits built found).1,
      (ThorSemanticEffects.legal ..).mp found⟩
  | some e => simp [found] at done

theorem checkedCall {f stmt} (ok : caller f stmt = some (.ok ())) :
    ∃ d call ops before zs tails neg tail,
      ThorPermitFlow.check callerContext {} ops = .ok before ∧
      branchCall f stmt = some (call,neg) ∧
      decideCall f d call (heap before.stock) {} = some (.ok zs) ∧
      zs.mapM (follow f stmt call neg tail ops) = some tails ∧
      ∀ p ∈ tails.flatten, ThorPermitFlow.Legal callerContext p ∧ discharged zs p := by
  simp only [caller,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨block,_,_,_,_,_,ops,_,⟨call,neg⟩,branch,_,_,⟨d,slot⟩,_,h⟩ := ok
  split at h
  · cases h
  · rename_i before checked
    obtain ⟨answer,invoked,rest⟩ := Option.bind_eq_some_iff.mp h
    cases answer with
    | error e => cases rest
    | ok zs =>
      obtain ⟨tails,more,endAt⟩ := Option.bind_eq_some_iff.mp rest
      refine ⟨d,call,ops,before,zs,tails,neg,_,checked,branch,invoked,more,?_⟩
      split at endAt
      · cases endAt
      · split at endAt
        · rename_i done
          exact fun p mem => ⟨(ThorSemanticEffects.legal ..).mp (by assumption) p mem,
            List.all_eq_true.mp done p mem⟩
        · cases endAt

end ThorSemanticProgram
