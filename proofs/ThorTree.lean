import ThorValues

/- A value tree uses declaration identities from the checked environment.
   Results and descriptors are copied before subsequent operands execute.
   A skipped store is distinct from a jump and from a zero-result call. -/
namespace ThorTree
open ThorSemantics ThorValues
open ThorExpr (Value)
open ThorEvaluation (Calls Bounds)
local notation "nextA" => ThorSemantics.bind

structure Context where
  mode : Bounds
  calls : Calls
  math : MathPow

inductive Failure where
  | orElse
  | panic (location : Nat) (required : Bool)
  | propagate (slots : List Nat) (statusSlot : Option Nat)

def readSlots : List Nat → Action Value
  | [] => done []
  | i::is => nextA (ThorEvaluation.fetch i) fun x =>
      nextA (readSlots is) fun xs => done (x::xs)

def onFailure (status : Int) : Failure → Action (Option Value)
  | .panic site required => nextA (mark site) fun _ =>
      nextA (mark (if status < 0 then 2*status.natAbs-1 else 2*status.toNat)) fun _ => stop (if required then .rejected else .trap)
  | .propagate slots statusSlot => nextA (readSlots slots) fun xs =>
      let saveStatus := match statusSlot with
        | none => done ()
        | some i => assign i .integer (.num status)
      nextA saveStatus fun _ => stop (.returned ((xs ++ [status]).map Scalar.num))
  | .orElse => stop .rejected

-- A nonempty mask describes all positions including blanks. The fallback
-- expression contains just the kept positions in their original order.
def keep : List Bool → Value → Option Value
  | [],[] => some []
  | b::bs,v::vs => (keep bs vs).map (if b then (v::·) else id)
  | _,_ => none

def payload (mask : List Bool) (success : Int) (vs : Value) :
    Action (Except Int (Option Value)) :=
  match vs.reverse with
  | [] => stop .rejected
  | status::back =>
    match keep mask back.reverse with
    | none => stop .rejected
    | some kept => done (if status = success then .ok (some kept) else .error status)

-- The target consumes the results from the front, dropping blanks as
-- they arrive. The final register must be the sole remaining status.
def project : List Bool → Value → Option (Value × Int)
  | [],[status] => some ([],status)
  | b::bs,x::xs => (project bs xs).map fun (kept,status) =>
      (if b then x::kept else kept,status)
  | _,_ => none

theorem projection (mask : List Bool) (xs : Value) (status : Int) :
    project mask (xs ++ [status]) = (keep mask xs).map (fun kept => (kept,status)) := by
  induction mask generalizing xs with
  | nil => cases xs <;> simp [project,keep]
  | cons b bs ih =>
    cases xs with
    | nil => cases bs <;> simp [project,keep]
    | cons x xs => cases b <;> simp [project,keep,ih,Function.comp_def]

def registers (mask : List Bool) (success : Int) (vs : Value) :
    Action (Except Int (Option Value)) :=
  match project mask vs with
  | none => stop .rejected
  | some (kept,status) => done (if status = success then .ok (some kept) else .error status)

theorem results (mask : List Bool) (success : Int) (vs : Value) :
    registers mask success vs = payload mask success vs := by
  have rwback := List.reverse_reverse vs
  cases e : vs.reverse with
  | nil =>
    rw [e] at rwback
    subst vs
    cases mask <;> rfl
  | cons status back =>
    rw [e,List.reverse_cons] at rwback
    subst vs
    simp only [registers,payload,e,projection]
    cases keep mask back.reverse <;> rfl

inductive Tree where
  | leaf (t : ThorInput.Term)
  | literal (xs : Value)
  | skip
  | trap
  | round (fmt : Format) (negative : Bool) (n : Nat) (e : Int)
  | pair (a b : Tree)
  | op (o : Op) (a b : Tree)
  | cond (g a b : Tree)
  | switch (selector arms : Tree)
  | arm (cmp : Compare) (bound yes rest : Tree)
  | attempt (mask : List Bool) (success : Int) (mode : Failure) (call fallback : Tree)

-- Represent a finite float with its sign, significand and scale. Infinity
-- uses a separate tag. An operand cannot treat a missing store as a value.
def encode : Rounded → Value
  | .finite neg n e => [0,flag neg,n,e]
  | .infinity neg => [1,flag neg,0,0]

abbrev Result := Option Value
def need : Result → Action Value
  | some v => done v | none => stop .rejected

def single : Result → Action Int
  | some [v] => done v | _ => stop .rejected

def test : Result → Action Bool
  | some [0] => done false | some [1] => done true | _ => stop .rejected

def arity (mask : List Bool) : Result → Action Result
  | some vs => if vs.length = mask.count true then done (some vs) else stop .rejected
  | none => stop .rejected

def eval (c : Context) (tag : Int) : Tree → Action Result
  | .leaf t => nextA (ThorEvaluation.evaluate c.mode c.calls t) fun x => done (some [x])
  | .literal xs => done (some xs)
  | .skip => done none
  | .trap => stop .trap
  | .round f b n e => done (some (encode (convert false f b n e)))
  | .pair a b => nextA (eval c tag a) fun u => nextA (need u) fun x =>
      nextA (eval c tag b) fun v => nextA (need v) fun y => done (some (x++y))
  | .op o a b => nextA (eval c tag a) fun u => nextA (need u) fun x =>
      nextA (eval c tag b) fun v => nextA (need v) fun y =>
      nextA (operate false c.math o x y) fun z => done (some z)
  | .cond g a b => nextA (eval c tag g) fun r => nextA (test r) fun ok =>
      if ok then eval c tag a else eval c tag b
  | .switch s arms => nextA (eval c tag s) fun v => nextA (single v) fun x => eval c x arms
  | .arm cmp b a rest => nextA (eval c tag b) fun v => nextA (single v) fun y =>
      if predicate cmp tag y then eval c tag a else eval c tag rest
  | .attempt mask success mode x fallback =>
      nextA (eval c tag x) fun r => nextA (need r) fun xs =>
      nextA (payload mask success xs) fun
      | .ok v => done v
      | .error status => match mode with
        | .orElse => nextA (eval c tag fallback) (arity mask)
        | m => onFailure status m

-- Odin temporaries plug into a continuation. A producer can choose an
-- alternative or return/trap without reaching the consuming statement.
abbrev Program (R α : Type) := (α → Action R) → Action R

def save (a : Action α) : Program R α := nextA a
def into (p : Program R α) (f : α → Program R β) : Program R β := fun k => p fun x => f x k

theorem fusion {R : Type} (a : Action α) (b : α → Action β) :
    into (R := R) (save a) (fun x => save (b x)) = save (nextA a b) := by
  funext k
  exact (funext (associate a b k)).symm

def compile (c : Context) (tag : Int) : Tree → Program R Result
  | .leaf t => into (save (ThorEvaluation.execute c.mode c.calls (ThorEvaluation.lower t)))
      fun x => save (done (some [x]))
  | .literal xs => save (done (some xs))
  | .skip => save (done none)
  | .trap => save (stop .trap)
  | .round f b n e => save (done (some (encode (convert true f b n e))))
  | .pair a b => into (compile c tag a) fun u => into (save (need u)) fun x =>
      into (compile c tag b) fun v => into (save (need v)) fun y => save (done (some (x++y)))
  | .op o a b => into (compile c tag a) fun u => into (save (need u)) fun x =>
      into (compile c tag b) fun v => into (save (need v)) fun y =>
      into (save (operate true c.math o x y)) fun z => save (done (some z))
  | .cond g a b => into (compile c tag g) fun r => into (save (test r)) fun ok =>
      if ok then compile c tag a else compile c tag b
  | .switch s arms => into (compile c tag s) fun v => into (save (single v)) fun x =>
      compile c x arms
  | .arm cmp b a rest => into (compile c tag b) fun v => into (save (single v)) fun y =>
      if predicate cmp tag y then compile c tag a else compile c tag rest
  | .attempt mask success mode x fallback =>
      into (compile c tag x) fun r => into (save (need r)) fun xs =>
      into (save (registers mask success xs)) fun
      | .ok v => save (done v)
      | .error status => match mode with
        | .orElse => into (compile c tag fallback) fun v => save (arity mask v)
        | m => save (onFailure status m)

private theorem fork {R : Type} (p : Prop) [Decidable p] (a b : Action α) :
    (if p then save (R := R) a else save b) = save (if p then a else b) := by split <;> rfl

theorem nesting {R : Type} (c : Context) (tag : Int) (x : Tree) :
    compile (R := R) c tag x = save (eval c tag x) := by
  induction x generalizing tag with
  | attempt mask success mode x fallback ih jh =>
    simp only [compile,eval,ih,jh,fusion,results]
    conv => rhs; rw [← fusion]
    apply congrArg (into (save (eval c tag x)))
    funext r
    conv => rhs; rw [← fusion]
    apply congrArg (into (save (need r)))
    funext xs
    conv => rhs; rw [← fusion]
    apply congrArg (into (save (payload mask success xs)))
    funext v
    cases v <;> cases mode <;> rfl
  | _ => simp only [compile, eval, *, ThorEvaluation.expression, conversion, operators, fork, fusion]

def assignSource (c : Context) (dst : List ThorInput.Term) (rhs : Tree) : Cmd :=
  nextA (ThorEvaluation.collect (ThorEvaluation.destination c.mode c.calls) dst) fun ps =>
    nextA (eval c 0 rhs) fun
      | none => done ()
      | some vs => ThorEvaluation.stores ps vs

def assignTarget (c : Context) (dst : List ThorInput.Term) (rhs : Tree) : Cmd :=
  ThorEvaluation.registers (ThorEvaluation.pointer c.mode c.calls) (dst.map ThorEvaluation.lower)
    fun ps => compile c 0 rhs fun
    | none => done ()
    | some vs => ThorEvaluation.writeList ps vs

theorem capture (c : Context) (dst : List ThorInput.Term) (rhs : Tree) :
    assignTarget c dst rhs = assignSource c dst rhs := by
  unfold assignTarget assignSource
  rw [ThorEvaluation.collected _ _ (ThorEvaluation.pinning c.mode c.calls)]
  simp only [nesting,save,ThorEvaluation.written]

theorem skip_stores (c : Context) (dst : List ThorInput.Term) (rhs : Tree)
    (s t u : World) (ps : List ThorEvaluation.Place)
    (pin : ThorEvaluation.collect (ThorEvaluation.destination c.mode c.calls) dst s = (.ok ps,t))
    (arm : eval c 0 rhs t = (.ok none,u)) :
    assignTarget c dst rhs s = (.ok (),u) := by
  simp [capture,assignSource,ThorSemantics.bind,pin,arm,done]

end ThorTree
