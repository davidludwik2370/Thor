import P3GeneralSourceObjectCopy
import P3GeneralSourceShareInvoke
import P3GeneralSourceGraph

namespace Production.Standard.General.Source.Raw.Objects
open PartC (Effect Site Ref)
open Sequence.Fold Control Resolved.Core Equations
open ThorFrontParse (Tree)
set_option autoImplicit false

def language (s : Universe) (a : Catalog.Answers) :=
  classify s a (Types.definitions s a)

def Operation.label : Operation → String
  | .clone => "source"
  | .free => "root"

def operation : String → Option Operation
  | "deepclone" => some .clone
  | "deepfree" => some .free
  | _ => none

def selected (c : Body.Context) (env : Lexical) (t : Tree) : Option Operation := do
  operation (← Service.memberName c env t .graph <|> Service.memberName c env t .basic)

-- These root types trigger the generic declaration's mandatory check,
-- even for nil. The separate schema check runs on non-nil roots only.
def denied : Ground → Bool
  | .native "rawptr" | .native "any" | .pointer true _ | .callable .. => true
  | _ => false

structure Request (c : Body.Context) where
  site : Site
  op : Operation
  ty : Ground
  arg : Body.Piece c

def operand (c : Body.Context) (env : Lexical) (t : Tree) (op : Operation) :
    Option (Ground × Body.Piece c) := do
  let [arg] := (← Service.associate c.unit t [op.label]).args | none
  let e ← Body.expression c env arg
  let [.pointer false ty] ← e.inferred | none
  let x ← Body.place c (site c.unit arg) e [(.pointer false ty,.value)]
  guard (x.tests.all (·.value))
  return (ty,x)

def request (c : Body.Context) (env : Lexical) (t : Tree) : Option (Request c) := do
  let op ← selected c env t
  let pair ← operand c env t op
  return ⟨site c.unit t,op,pair.1,pair.2⟩

variable {c : Body.Context}

def project (r : Request c) : Option (Control.Project Item) := do
  let rows ← Initial.graph c.src c.answers c.cmd r.arg.targets
  guard (Views.valid rows)
  return Body.executableBody rows c.head.key

def sourceRef (x : Item) : Option (Option Ref) := do
  if Sharing.nullSource x then return none
  let .data (.record v) := x | none
  return some (← Sharing.reference v)

def input (r : Request c) (x : Item) (io : Resources) (h : Heap) : Option Input := do
  guard (!denied r.ty)
  return ⟨language c.src c.answers,r.ty,r.op,← sourceRef x,io,h⟩

-- The subexpression's effects, updated store and fresh serial precede
-- discovery. No caller can supply a list of reachable objects or edges.
structure Interprets (env : Lexical) (tree : Tree) (locals : Layout.Activation Item)
    (r : Request c) (io : Resources) (h : Heap) (serial last : Nat)
    (es : List Effect) (out : Reply) : Prop where
  original : request c env tree = some r
  evaluated : ∃ a x k i, project r = some a ∧
    Control.Runs a (Layout.instantiate r.arg.code locals) h serial es (.normal [x]) k last ∧
    input r x io k = some i ∧ Computes i out

theorem admissible {r : Request c} {env tree locals io h serial last es out}
    (e : Interprets env tree locals r io h serial last es out) :
    selected c env tree = some r.op ∧ denied r.ty = false := by
  obtain ⟨a,x,k,i,_,_,p,_⟩ := e.evaluated
  have q := e.original
  constructor
  · simp only [request,Bind.bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at q
    obtain ⟨op,which,pair,_,rfl⟩ := q
    exact which
  · cases bad : denied r.ty
    · rfl
    · simp [input,bad,guard] at p
      contradiction

-- Adapters use the same relation for the private heap snapshots of
-- shared handles. A finite witness can supply a result, never an error
-- inferred from running out of steps.
def snapshot (read : Description) (io : Resources) (n : Nat) (op : Operation)
    (ty : Ground) (r : Ref) (h : Heap) : Option Reply := do
  let .pointer false elem := ty | none
  guard (!denied elem)
  visit (advance ⟨read,elem,op,some r,io,h⟩) n .start

def Fault.name : Fault → String
  | .invalidAllocator => "Invalid_Allocator"
  | .allocationFailed => "Allocation_Failed"
  | .unsupportedType => "Unsupported_Type"
  | .invalidData => "Invalid_Data"
  | .sizeOverflow => "Size_Overflow"
  | .unsupportedReference => "Unsupported_Reference"
  | .freeFailed => "Free_Failed"

def support (base : Sharing.Support) (read : Description) (io : Resources) (n : Nat) :
    Sharing.Support := {base with
  clone := fun ty r h => do
    let ⟨v,k⟩ ← snapshot read io n .clone ty r h
    match v with
    | .ok (some d) => return (.ok d,k)
    | .ok none => none
    | .error e => return (.error e.name,k)
  release := fun ty r h => do
    let ⟨v,k⟩ ← snapshot read io n .free ty r h
    match v with
    | .ok none => return (.ok (),k)
    | .ok (some _) => none
    | .error e => return (.error e.name,k)}

theorem witnessed {read io n op ty r h answer}
    (hit : snapshot read io n op ty r h = some answer) :
    ∃ elem, ty = .pointer false elem ∧ denied elem = false ∧
      Computes ⟨read,elem,op,some r,io,h⟩ answer := by
  unfold snapshot at hit
  split at hit
  · rename_i t
    refine ⟨t,rfl,?_⟩
    cases bad : denied t
    · exact ⟨rfl,n,by simpa [bad,guard] using hit⟩
    · simp [bad,guard] at hit
      contradiction
  · contradiction


end Production.Standard.General.Source.Raw.Objects
