import P3GeneralPolicy
import P3GeneralClosure
import P3GeneralDelivery

/- Allocation effects of the retained runtime tree. Frame storage,
   including the backing of a fixed array, is not a heap request. The
   graph is keyed by specialization. Compile-time choices and host
   evaluation have already removed the operations they do not retain. -/
namespace Production.Standard.General.Resolved.Core.Allocation
open PartC
set_option autoImplicit false

-- Exclude hidden logical-number copies. A field whose storage type
-- is another named record requires a separate recursive layout proof.
def flat (shape : Calls.Shape) :=
  shape.layout.fields.all fun f => ["int","bool","string","[]int"].contains f.2.2

def ordinary : Abi → Bool
  | .big _ | .base (.formal _) => false
  | .fixed _ elem | .literalSpan elem => ordinary elem
  | .base (.record shape) | .guarded shape _ => flat shape
  | _ => true

def promoted : Abi → Bool
  | .fixed _ elem => promoted elem
  | .base (.record shape) | .guarded shape _ =>
    shape.layout.fields.any (fun f => ["string","[]int"].contains f.2.2)
  | .dynamicInts _ | .base (.table _) | .base (.zipped _) => true
  | ty => Delivery.requiresDelivery ty

def classify : Operation → Policy.Action
  | .integerSet | .promoteFields .. | .makeRows _ | .makeView | .cloneView | .sortedView | .buildText | .cloneText
  | .dynamic .make | .dynamic .reserve | .dynamic .resize | .dynamic (.append _) => .allocate
  -- The standard output operations only cover the fixed installed SDK
  -- adapters. All operand effects still run before the adapter.
  | .printText | .println => .nonAllocating
  | .exactOp .. | .disposeField _ | .release | .scopedOwner => .mayAllocate
  | .present .. | .renderField .. => .unresolved
  | .initialize t | .construct _ t | .ascribe t => if ordinary t then .nonAllocating else .unresolved
  | .record shape _ | .localCell (.record shape) => if flat shape then .nonAllocating else .unresolved
  | .dynamic (.localHeader _) | .dynamic (.view _) | .dynamic .capacity | .dynamic .clear
  | .dynamic .pop | .runtimeBarrier | .scalarCell _ | .scalar _
  | .element .. | .localArray | .readOnlyInts .. | .passArray | .receiveArray
  | .parameterItem .. | .view | .protect | .observe .. | .concatenate | .membership
  | .literalRows _ | .literalSpan .. | .extreme .. | .copyView | .sumView
  | .parseSigned .. | .reverseView | .lookupKey | .sequenceView | .floatRoot
  | .floatDivide | .floatNeg | .floatInteger | .floatCast .. | .binary .. | .arithmetic ..
  | .remainder .. | .negate | .seal .. | .replaceView .. | .field ..
  | .packField _ | .readField _ | .slotField _
  | .fieldPlace .. | .length | .subscript .. | .address | .dereference | .localCell ..
  | .localCallback .. | .load | .retire | .affix .. | .spread _ => .nonAllocating

abbrev Steps := List Policy.Operation
def event (p : Site) : Policy.Action → Steps
  | .nonAllocating => []
  | act => [⟨p,act⟩]

-- Only a bare callback slot is writable here. Address formation
-- admits int/bool cells, never callback cells. Invalidate a binding
-- for all loops, branches and cleanups containing a write to it.
def targets (dst : List Expr) : List Callee :=
  dst.filterMap fun
    | .name k => some k
    | _ => none

mutual
def writes : Expr → List Callee
  | .literal _ | .name _ | .leave .. | .again .. | .fall .. | .trapAt .. => []
  | .list xs | .primitive _ _ xs | .ret _ xs | .direct _ _ xs => changes xs
  | .gather _ _ _ lo hi _ row => writes lo ++ writes hi ++ writes row
  | .callback _ _ f xs => writes f ++ changes xs
  | .statementSwitch _ arms => changedArms arms
  | .select _ arms absent => changedArms arms ++ writes absent
  | .assign _ lhs rhs | .namedReturn _ lhs rhs => targets lhs ++ changes lhs ++ changes rhs
  | .thenDo a b | .local _ a b | .ensure a b => writes a ++ writes b
  | .conditional a b c | .loop _ a b c => writes a ++ writes b ++ writes c
  | .label _ a => writes a
def changes : List Expr → List Callee
  | [] => []
  | x::xs => writes x ++ changes xs
def changedArms : List (Option Expr × Expr) → List Callee
  | [] => []
  | (none,body)::xs => writes body ++ changedArms xs
  | (some test,body)::xs => writes test ++ writes body ++ changedArms xs
end

abbrev Bindings := List (Callee × Callee)

def resolve (env : Bindings) : Expr → Option Callee
  | .literal (.callback k) => k
  | .name k | .primitive _ .load [.name k] => env.lookup k
  | .primitive _ (.ascribe _) [e] | .primitive _ (.localCallback ..) [e] => resolve env e
  | _ => none

-- A direct assignment can re-establish the target for the rest of a
-- sequence. A join with conflicting targets remains unresolved.
def remember (env : Bindings) (key : Callee) (value body : Expr) : Bindings :=
  let outer := env.filter (·.1 != key)
  match resolve env value with
  | some k => if (writes body).contains key then outer else (key,k)::outer
  | none => outer

def following (env : Bindings) (first rest : Expr) :=
  match first with
  | .assign _ [.name k] [rhs] => remember env k rhs rest
  | _ => env

-- Inspect all retained branches and the cleanup expression, even if a
-- particular execution would return early. A callback value alone does
-- not invoke its target. An unknown target is never a proof.
mutual
def scan (env : Bindings) : Expr → Steps
  | .literal _ | .name _ | .leave .. | .again .. | .fall .. => []
  | .trapAt p _ => event p .reporting
  | .list xs | .ret _ xs => operands env xs
  | .primitive p op xs => operands env xs ++ event p (classify op)
  | .gather p _ _ lo hi _ row => scan env lo ++ scan env hi ++ event p .allocate ++ scan env row
  | .direct p key xs => operands env xs ++ event p (.target key)
  | .callback p _ f xs =>
    let act := ((resolve env f).map Policy.Action.target).getD .unresolved
    scan env f ++ operands env xs ++ event p act
  | .statementSwitch _ arms => alternatives env arms
  | .select _ arms absent => alternatives env arms ++ scan env absent
  | .assign _ lhs rhs | .namedReturn _ lhs rhs => operands env lhs ++ operands env rhs
  | .thenDo a b => scan env a ++ scan (following env a b) b
  | .local ks init body =>
    let visible := match ks with
      | [key] => remember env key init body
      | _ => env.filter (fun row => !ks.contains row.1)
    scan env init ++ scan visible body
  | .ensure a b => scan env a ++ scan env b
  | .conditional a b c | .loop _ a b c => scan env a ++ scan env b ++ scan env c
  | .label _ a => scan env a
def operands (env : Bindings) : List Expr → Steps
  | [] => []
  | x::xs => scan env x ++ operands env xs
def alternatives (env : Bindings) : List (Option Expr × Expr) → Steps
  | [] => []
  | (none,body)::xs => scan env body ++ alternatives env xs
  | (some test,body)::xs => scan env test ++ scan env body ++ alternatives env xs
end

abbrev Graph := List (Callee × Steps)
def summary (d : Decl) : Steps :=
  let ports := d.head.inputs.map (·.param.type) ++ d.head.signature.results
  if !ports.all ordinary then event d.head.key.1 .unresolved
  else if d.head.pureFn && d.head.signature.results.any promoted then event d.head.key.1 .allocate
  else scan [] d.body

def extract (ds : Files) : Graph := ds.flatten.map fun d => (d.head.key,summary d)

-- Retain only nodes with defined bodies and permitted outgoing
-- edges. A component with mutual recursion can survive intact.
def allowed (keys : List Callee) (op : Policy.Operation) : Bool :=
  match op.action with
  | .target key => decide (key ∈ keys)
  | .nonAllocating | .reporting => true
  | .unresolved | .mayAllocate | .allocate => false

def ok (g : Graph) (keys : List Callee) (key : Callee) :=
  (g.lookup key).any fun steps => steps.all (allowed keys)

def prune (g : Graph) : Nat → List Callee → List Callee
  | 0,keys => keys
  | n+1,keys =>
    let rest := keys.filter (ok g keys)
    if rest.length == keys.length then rest else prune g n rest

def check (g : Graph) (roots : List Callee) :=
  let keys := prune g g.length (g.map Prod.fst)
  keys.all (ok g keys) && roots.all (fun k => decide (k ∈ keys))

def effects (g : Graph) : Policy.Effects := fun k => (g.lookup k).getD (event k.1 .unresolved)

theorem sound {g roots} (checked : check g roots) {root} (required : root ∈ roots) :
    Policy.noAllocation (effects g) root := by
  let keys := prune g g.length (g.map Prod.fst)
  obtain ⟨members,reach⟩ := Bool.and_eq_true_iff.mp checked
  have keep : root ∈ keys := of_decide_eq_true (List.all_eq_true.mp reach _ required)
  apply Policy.closed (inv := fun k => k ∈ keys) _ keep
  intro k inKeys op present
  have good := List.all_eq_true.mp members _ inKeys
  unfold ok at good
  unfold effects at present
  cases h : g.lookup k with
  | none => simp [h] at good
  | some steps =>
    simp only [h,Option.getD_some] at present
    simp only [h,Option.any_some] at good
    have permit := List.all_eq_true.mp good _ present
    cases a : op.action <;> simp [allowed,a] at permit ⊢ <;> assumption

end Production.Standard.General.Resolved.Core.Allocation
