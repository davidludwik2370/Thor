import P3GeneralFoldTypes
import P3GeneralFoldLayout

namespace Production.Standard.General.Source.Sequence.Fold.Inference
open PartC (Callee Value)
open Application
set_option autoImplicit false

-- A type variable occurrence is a path through a resolved type
-- expression. Names denote the binders of this declaration. Captures
-- belong to the enclosing specialization. Aliases are already resolved.
inductive Part where
  | array | slice | dynamic | pointer | domain | range | member (i : Nat)
  | set | argument (i : Nat) | result (i : Nat) | representation

def projectPart (layouts : Layouts) : Part → Ground → Option Ground
  | .array, .fixed _ t | .slice, .slice t | .dynamic, .dynamic t
  | .set, .set t | .pointer, .pointer _ t => some t
  | .domain, .map k _ => some k
  | .range, .map _ t => some t
  | .member i, .aggregate _ fs => fs[i]?.map Prod.snd
  | .argument i, .callable _ _ xs _ => xs[i]?.map Parameter.type
  | .result i, .callable _ _ _ rs => rs[i]?
  | .representation, .declared k => layouts k
  | .representation, t => some t
  | _, _ => none

def projectType (layouts : Layouts) : List Part → Ground → Option Ground
  | [], t => some t
  | step :: path, t => (projectPart layouts step t).bind (projectType layouts path)

-- Binder sources are input slots in declaration order, not the order
-- in which arguments are written. A result can use a type but cannot
-- guess a polymorphic type for an otherwise unconstrained argument.
structure Origin where
  index : Nat
  path : List Part

inductive Occurrence where
  | input (atSlot : Origin)
  | output (index : Nat) (path : List Part)

structure Pattern where
  name : String
  fromInput : Origin
  constrained : Bool
  uses : List Occurrence

def read (layouts : Layouts) (d : Declaration) : Occurrence → Option Ground
  | .input a => do
    let f ← d.original.inputs[a.index]?
    projectType layouts a.path f.param.type
  | .output i path => do
    let r ← d.original.outputs[i]?
    projectType layouts path r.type

-- The source of an untyped constant is its native default type.
-- An unresolved contextual operand has no independent type evidence.
-- Omitted operands may contribute a typed declaration default only.
inductive Operand where
  | typed (type : Ground)
  | constant (nativeDefault : Ground)
  | contextual

def Operand.witness : Operand → Option Ground
  | .typed t | .constant t => some t
  | .contextual => none

abbrev Raw := List (List Operand)
structure Scheme where
  implicitTypes : List Pattern
  defaults : List (PartC.Site × Ground)
  -- Resolved source attributes. A rest slot is scored by element
  -- before packing. A named slice actual for that slot scores once.
  rest : Option Nat := none
  valueDimensions : Bool := false

def derive (layouts : Layouts) (d : Declaration) (s : Scheme)
    (args : List (Nat × Operand)) (a : Origin) : Option Ground := do
  let f ← d.original.inputs[a.index]?
  guard (!d.typeInputs.contains f.name)
  let t ← match args.lookup a.index with
    | some supplied => supplied.witness
    | none => if (d.defaults.lookup f.binder).isSome then s.defaults.lookup f.binder else none
  projectType layouts a.path t

-- The pre-conversion evidence, the post-conversion signature, the
-- lexical type consulted by constraints and the key must all agree.
def Matches (tags : TypeTokens) (layouts : Layouts) (d : Declaration)
    (s : Scheme) (args : List (Nat × Operand))
    (env : Lexical Ground) (b : Pattern) : Prop :=
  ∃ t, derive layouts d s args b.fromInput = some t ∧
    read layouts d (.input b.fromInput) = some t ∧
    nearest env b.name = some t ∧ d.original.key.2.lookup ("$" ++ b.name) = some (tags.token t) ∧
    (∀ use ∈ b.uses, read layouts d use = some t) ∧
    -- Two occurrences inside a single pattern must unify before any
    -- conversion of a later independent argument is considered.
    ∀ path, Occurrence.input ⟨b.fromInput.index,path⟩ ∈ b.uses →
      derive layouts d s args ⟨b.fromInput.index,path⟩ = some t

def Binds (tags : TypeTokens) (layouts : Layouts) (d : Declaration)
    (s : Scheme) (raw : Raw) (call : Invocation) (env : Lexical Ground) : Prop :=
  let names := d.typeInputs ++ s.implicitTypes.map Pattern.name
  names.Nodup ∧ (s.defaults.map Prod.fst).Nodup ∧
    (∀ i, s.rest = some i → i < d.original.inputs.length) ∧
    (∀ key ∈ d.original.key.2.map Prod.fst, key.startsWith "$" →
      ∃ n ∈ names, key = "$" ++ n) ∧
    ∃ groups args, associate d call = some groups ∧
      place (groups.map Group.original) raw = some args ∧
      ∀ b ∈ s.implicitTypes, Matches tags layouts d s args env b

theorem agreement {tags layouts d s args env b}
    (ok : Matches tags layouts d s args env b) {u} (mem : u ∈ b.uses) :
    read layouts d u = derive layouts d s args b.fromInput := by
  obtain ⟨t,got,_,_,_,uses,_⟩ := ok
  exact (uses u mem).trans got.symm

theorem repeatWithin {tags layouts d s args env b}
    (ok : Matches tags layouts d s args env b) {path}
    (mem : Occurrence.input ⟨b.fromInput.index,path⟩ ∈ b.uses) :
    derive layouts d s args ⟨b.fromInput.index,path⟩ = derive layouts d s args b.fromInput := by
  obtain ⟨t,got,_,_,_,_,repeated⟩ := ok
  exact (repeated _ mem).trans got.symm

theorem identity {tags layouts d s args env b env' d' s' args' b'}
    (first : Matches tags layouts d s args env b)
    (other : Matches tags layouts d' s' args' env' b')
    (same : d.original.key = d'.original.key) (name : b.name = b'.name) :
    derive layouts d s args b.fromInput = derive layouts d' s' args' b'.fromInput := by
  obtain ⟨a,got,_,_,key,_⟩ := first
  obtain ⟨c,also,_,_,key',_⟩ := other
  rw [same,name] at key
  rw [got,also,tags.unique (Option.some.inj (key.symm.trans key'))]

end Production.Standard.General.Source.Sequence.Fold.Inference
