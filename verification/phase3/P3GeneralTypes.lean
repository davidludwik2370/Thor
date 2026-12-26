import P3GeneralScopes

/- Source types are resolved before representation. Declarations use
   their defining occurrence and substitutions. Structural types include
   the types of their constituents. An alias resolves to its target. -/
namespace Production.Standard.General
open PartC
set_option autoImplicit false

-- Inherited identifiers and tags here are resolved Odin identities
-- under the selected configuration, never pretty-printed type names.
-- A nominal declaration refers back to its definition without recursively
-- expanding its fields. This also permits recursive pointer types.
-- Keep permissions and caller metadata attached to the input even
-- when its concrete value can be passed through the same ABI.
structure Parameter (α : Type) where
  type : α
  permission : Calls.Permission := .inferred
  supplied : Option (Bool × Calls.Capture) := none
  -- A rest slot and an ordinary slice have different source calling
  -- conventions, even though the callee sees the same stored type.
  variadic : Bool := false
  deriving DecidableEq

inductive Ground where
  | native (key : String)
  | declared (key : Callee)
  | fixed (count : Nat) (element : Ground)
  | slice (element : Ground)
  | dynamic (element : Ground)
  | map (key element : Ground)
  | set (element : Ground)
  | pointer (many : Bool) (element : Ground)
  | aggregate (kind : String) (fields : List (String × Ground))
  | callable (pureFn : Bool) (convention : String)
      (inputs : List (Parameter Ground)) (results : List Ground)

structure Signature (α : Type) where
  pureFn : Bool
  convention : String
  arguments : List (Parameter α)
  results : List α
  deriving DecidableEq

def Signature.key (s : Signature Ground) :=
  Ground.callable s.pureFn s.convention s.arguments s.results

theorem Signature.distinct {s t : Signature Ground} :
    s.key = t.key ↔ s = t := by
  cases s
  cases t
  simp [key]

-- A caller can override an ordinary := default. That default is used
-- at the call site whose declared interface supplies it. Only :> makes
-- the source of the argument mandatory through a callback conversion.
def Parameter.contract {α} (p : Parameter α) : Parameter α :=
  {p with supplied := p.supplied.filter Prod.fst}

-- Compatibility for a direct conversion with the same parameter
-- contracts. No inference, adapter generation or ABI-based conversion.
def Signature.Accepts {α} (dest src : Signature α) : Prop :=
  (dest.pureFn → src.pureFn) ∧ dest.convention = src.convention ∧
    dest.arguments.map Parameter.contract = src.arguments.map Parameter.contract ∧
    dest.results = src.results

theorem Signature.compose {α} {a b c : Signature α}
    (ab : b.Accepts a) (bc : c.Accepts b) : c.Accepts a :=
  ⟨fun x => ab.1 (bc.1 x),bc.2.1.trans ab.2.1,
    bc.2.2.1.trans ab.2.2.1,bc.2.2.2.trans ab.2.2.2⟩

def contractOf (a : Calls.Arrow) : Signature Calls.Port :=
  ⟨a.pureFn,"odin",a.inputs.map fun x => ⟨x,.inferred,x.type.capture,false⟩,a.result.toList⟩

theorem callback (dest src : Calls.Arrow) :
    (contractOf dest).Accepts (contractOf src) ↔ dest.accepts src = true := by
  have parameters (xs ys : List Calls.Port) :
      (xs.map fun x => Parameter.mk x .inferred x.type.capture false).map Parameter.contract =
        (ys.map fun x => Parameter.mk x .inferred x.type.capture false).map Parameter.contract ↔ xs = ys := by
    constructor
    · intro h
      simpa [List.map_map,Function.comp_def,Parameter.contract] using congrArg (List.map Parameter.type) h
    · exact fun h => h ▸ rfl
  simp only [contractOf,Signature.Accepts,parameters,Calls.Arrow.accepts]
  cases dest.pureFn <;> cases src.pureFn <;> cases dest.result <;>
    cases src.result <;> simp

-- A result list stays positional, whether or not its components have
-- names. Materializing a record for a result query is a separate rule.
structure Result (α : Type) where
  type : α
  binder : Option (String × Site) := none

def results (h : Calls.Header) : List (Result Calls.Ty) :=
  if h.outputs.isEmpty then h.result.toList.map fun t => ⟨t,none⟩
  else h.outputs.map fun x => ⟨x.ty,x.binder⟩

theorem ordered (h : Calls.Header) :
    (results h).map Result.type = h.results ∧
    (results h).filterMap (fun r => r.binder.map (fun b => (b.1,b.2,r.type))) =
      h.resultVars.map (fun pair => (pair.1,pair.2.atName,pair.2.ty)) := by
  simp only [results,Calls.Header.resultVars,Calls.Header.results]
  cases h with
  | mk _ _ _ _ result _ _ _ _ _ _ _ outputs =>
    cases outputs with
    | nil => cases result <;> exact ⟨rfl,rfl⟩
    | cons x xs =>
      suffices ∀ os : List Calls.Output,
        (os.map (fun o => Result.mk o.ty o.binder)).filterMap
          (fun r => r.binder.map (fun b => (b.1,b.2,r.type))) =
        (os.filterMap (fun o => o.binder.map fun p => (p.1,p.2,o.ty))) by
        simpa [List.map_filterMap,Function.comp_def,Option.map_map] using this (x::xs)
      intro os
      induction os with
      | nil => rfl
      | cons a os ih => cases hb : a.binder <;> simp [hb,ih]

-- The mathematical value is tested before machine conversion. The
-- target chooses the width, including for int and uint. A positive bit
-- count is represented by its predecessor, so there is no zero-bit case.
structure Integer where
  signed : Bool
  remaining : Nat
  deriving DecidableEq

def Integer.Fits (k : Integer) (i : Int) :=
  let bound : Int := 2 ^ (if k.signed then k.remaining else k.remaining + 1)
  (if k.signed then -bound else 0) ≤ i ∧ i < bound

theorem contextual {name : String} {signed : Bool} {bits : Nat}
    (ty : Constants.numeric name = some (signed,bits+1)) (i : Int) :
    Constants.holds (.number name) (.num i) = true ↔ (Integer.mk signed bits).Fits i := by
  simp [Constants.holds,Constants.fits,ty,Integer.Fits]

theorem integerLiteral (i : Int) :
    (Calls.materialize (.integer i)).isSome ↔ (Integer.mk true 63).Fits i := by
  by_cases ok : -9223372036854775808 ≤ i ∧ i < 9223372036854775808
  · simp [Calls.materialize,guard,Integer.Fits,ok.1,ok.2]
  · simp [Calls.materialize,guard,Integer.Fits,ok,show (failure : Option Unit) = none from rfl]

end Production.Standard.General
