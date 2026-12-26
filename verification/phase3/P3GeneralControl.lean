import P3GeneralTerms
import P3GeneralOutcomes
import P3MapMachine

-- Carry the resolved lexical origin to the action. It is evidence for
-- the lifetime judgment, never an extra argument to the heap operation.
namespace Production.Standard.General.Lifetime
open PartC
set_option autoImplicit false

structure AccessPath where
  localSlot : Slot
  path : Route
  allocation : Window
  epoch : Option Nat
  lineage : List Slot
  deriving DecidableEq

end Production.Standard.General.Lifetime

/- Evaluation of resolved terms. Stack frames have no access to a heap.
   Every action, including through a callback or during cleanup, passes
   through the same interpreter as ordinary memory-safety obligations.
   The next activation number is private to this sequential evaluator. -/
namespace Production.Standard.General.Control
open PartC
set_option autoImplicit false

inductive Exit (α : Type) where
  | normal (values : List α)
  | ret (site : Site) (values : List α)
  | leave (site target : Site)
  | again (site target : Site)
  | fall (site target : Site)
  deriving DecidableEq

variable {α : Type}
def Exit.place : Exit α → Option Site
  | .normal _ => none
  | .ret p _ | .leave p _ | .again p _ | .fall p _ => some p

-- The table contains declarations, not invocations. Recursion does not
-- require an infinitely expanded syntax tree or a depth bound.
inductive Term (α : Type) where
  | finish (result : Exit α)
  | action (next : Flow.Instruction (Term α))
  | located (via : Lifetime.AccessPath) (next : Flow.Instruction (Term α))
  | bind (arg : Term α) (remaining : List α → Term α)
  | ensure (body : Term α) (later : Option Site → Term α)
  | handle (body : Term α) (resume : Exit α → Term α)
  | loop (label : Site) (body post : Term α)
  | call (key : Callee) (atUse : Site) (args : List α)
  | fresh (body : Nat → Term α)
  | readOnly (key : Callee) (raw : Value) (use : Window → Term α)
  | choose (branches : Nat → Term α)
  | expression (body : Term α)
  | onFinish (cleanup : Term α)

abbrev Body (α : Type) := Site → List α → Nat → Term α
abbrev Table (α : Type) := Callee → Option (Body α)

inductive Frame (α : Type) where
  | thenDo (next : List α → Term α)
  | unwind (delayed : Option Site → Term α)
  | saved (result : Exit α)
  | resume (next : Exit α → Term α)
  | iteration (label : Site) (body post : Term α)
  | caller
  | temporary (cleanup : List (Term α))
  | image (key : Callee) (raw : Value) (owner : Window)

-- Store the private owner below every program frame, including callers
-- and their deferred work. This realizes constant storage on first use.
-- Re-entry consults the same declaration and specialization, never an
-- equal payload at another declaration. Only the restricted view escapes.
def imageAt (key : Callee) : List (Frame α) → Option (Value × Window)
  | [] => none
  | .image k v w :: fs => if k == key then some (v,w) else imageAt key fs
  | _ :: fs => imageAt key fs

def imageView (w : Window) : Window := {w with mutable := false, owner := none}

structure State (α : Type) where
  current : Term α
  stack : List (Frame α)
  serial : Nat

def values (xs : List α) : Term α := .finish (.normal xs)
def skip : Term α := values []

def trap (p : Site) (why : String) : Term α := .action (.stop (.trapped p why))
def sequence (l r : Term α) : Term α := .bind l (fun _ => r)

-- An anonymous owner is registered only after successful creation.
-- A callee may never add cleanup to an expression in its caller.
def postpone (d : Term α) : List (Frame α) → Option (List (Frame α))
  | [] | .caller::_ => none
  | .temporary ds :: fs => some (.temporary (d::ds) :: fs)
  | f :: fs => (postpone d fs).map (f :: ·)

-- Traps and process exit bypass the entire stack. A successful
-- return is always a structured exit, even when it has no results.
def resume (encode : List α → List Value) (r : Exit α) (fs : List (Frame α))
    (n : Nat) : Flow.Instruction (State α) :=
  match fs with
  | [] => match r with
    | .normal vs | .ret _ vs => .stop (.returned (encode vs))
    | _ => .stop (.failed "unbound control transfer")
  | frame::rest =>
    let pass := Flow.Instruction.advance none none (State.mk (.finish r) rest n)
    match frame with
    | .thenDo k => match r with
      | .normal vs => .advance none none ⟨k vs,rest,n⟩
      | _ => pass
    | .resume k => .advance none none ⟨k r,rest,n⟩
    | .unwind delayed => .advance none none ⟨delayed r.place,.saved r::rest,n⟩
    | .saved old => match r with
      | .normal _ => .advance none none ⟨.finish old,rest,n⟩
      | _ => pass
    | .iteration label body post =>
      let more := Flow.Instruction.advance none none
        (State.mk post (.thenDo (fun _ => .loop label body post)::rest) n)
      match r with
      | .normal _ => more
      | .again _ l => if l = label then more else pass
      | .leave _ l => if l = label then .advance none none ⟨skip,rest,n⟩ else pass
      | _ => pass
    | .temporary [] => pass
    | .temporary (d::ds) => .advance none none ⟨d,.saved r :: .temporary ds :: rest,n⟩
    | .image key _ w => .release key.1 w ⟨.finish r,rest,n⟩
    | .caller => match r with
      | .normal _ => pass
      | .ret _ vs => .advance none none ⟨values vs,rest,n⟩
      | _ => .stop (.failed "jump across a call")

def step (table : Table α) (encode : List α → List Value)
    (s : State α) (choice : Nat) : Flow.Instruction (State α) :=
  let fs := s.stack
  let n := s.serial
  match s.current with
  | .finish r => resume encode r fs n
  | .action (.stop (.returned _)) | .located _ (.stop (.returned _)) => .stop (.failed "return bypassed scope exit")
  | .action inst | .located _ inst => Calls.Mapping.embed (fun t => State.mk t fs n) inst
  | .bind a k => .advance none none ⟨a,.thenDo k::fs,n⟩
  | .ensure a d => .advance none none ⟨a,.unwind d::fs,n⟩
  | .handle a k => .advance none none ⟨a,.resume k::fs,n⟩
  | .loop l body post => .advance none none ⟨body,.iteration l body post::fs,n⟩
  | .call f p args => match table f with
    | none => .stop (.failed "unlinked call")
    | some body => .advance none none ⟨body p args n,.caller::fs,n+1⟩
  | .fresh body => .advance none none ⟨body n,fs,n+1⟩
  | .choose k => .advance none none ⟨k choice,fs,n⟩
  | .expression body => .advance none none ⟨body,.temporary []::fs,n⟩
  | .onFinish d => match postpone d fs with
    | some fs' => .advance none none ⟨skip,fs',n⟩
    | none => .stop (.failed "temporary outside an expression")
  | .readOnly key raw use =>
    match imageAt key fs with
    | none => .allocate key.1 n 0 raw fun w =>
      ⟨use (imageView w), fs ++ [.image key raw w],n+1⟩
    | some (earlier,w) =>
      if earlier = raw then .advance none none ⟨use (imageView w),fs,n⟩
      else .stop (.failed "inconsistent constant data")

structure Project (α : Type) where
  pointerBytes : Nat
  positive : 0 < pointerBytes
  table : Table α
  entry : Context → Option (Term α)
  encode : List α → List Value

def Project.machine (p : Project α) : Flow.Machine where
  Control := State α
  pointerBytes := p.pointerBytes
  positive := p.positive
  start c := (p.entry c).map (fun body => ⟨body,[],0⟩)
  next := step p.table p.encode

def Project.plan (p : Project α) (publicNames : Public) (required : Context → Observation → Prop) :=
  Flow.Plan.accept ⟨p.machine,publicNames,required⟩

theorem Project.delivery (p : Project α) (api : Public) (req : Context → Observation → Prop)
    (w : ThorShipReads.World) (effects : List Effect) :
    Flow.resolve w effects (p.plan api req) =
      some (.valid (Flow.behavior p.machine api req effects)) ∧
    (Flow.behavior p.machine api req effects).memory = Flow.memory p.machine := ⟨rfl,rfl⟩

end Production.Standard.General.Control
