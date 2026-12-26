import P3GeneralFoldInference
import P3GeneralFoldRoute

namespace Production.Standard.General.Source.Sequence.Fold.Variadic
open PartC (Value Site)
open Inference
set_option autoImplicit false

-- The native conversion at a specific formal supplies its ordinary
-- variadic slice (including its backing) from the already evaluated
-- element values. A spread and a named slice already have a descriptor.
-- An empty rest uses the native nil default in the declaration.
abbrev Pack := List Value → Option Value

structure View where
  call : Invocation
  raw : Raw
  count : Nat

def positional (a : Invocation) :=
  (a.args.takeWhile (·.label.isNone)).flatMap (·.values)

def sliceType (x : Inference.Operand) : Inference.Operand :=
  match x.witness with
  | some t => .typed (.slice t)
  | none => .contextual

-- Derive the rest boundary from delivered values. The expression that
-- crosses it may also supply fixed arguments. Keep the original text
-- of that expression and of the entire call for caller metadata.
def project (src : Invocation) (hints : Raw) (slot : Option Nat)
    (spread : Bool) (pack : Pack) : Option View := do
  guard (src.args.length = hints.length)
  let actual := positional src
  let start := slot.getD actual.length
  let rest := actual.drop start
  guard (!spread || (slot.isSome && rest.length == 1))
  if spread then
    let last ← (src.args.takeWhile (·.label.isNone)).getLast?
    guard (last.values.length == 1)
  let mut args := []
  let mut raw := []
  let mut pos := 0
  let mut named := false
  for (arg,xs) in src.args.zip hints do
    guard (!xs.isEmpty && arg.values.length == xs.length)
    if arg.label.isSome then
      guard (xs.length == 1)
      named := true
    else
      guard (!named)
    if arg.label.isSome || pos + xs.length ≤ start || spread then
      args := arg :: args
      raw := xs :: raw
    else if pos ≤ start then
      let fixed := start - pos
      let ty ← xs[fixed]?
      let packed := (supplied rest).bind pack
      args := {arg with values := arg.values.take fixed ++ [packed]} :: args
      raw := (xs.take fixed ++ [sliceType ty]) :: raw
    pos := pos + xs.length
  return ⟨⟨src.callee,args.reverse⟩,raw.reverse,rest.length⟩

-- Positional calls score each supplied rest operand. An explicitly
-- named slice scores as one ordinary argument. An absent rest scores
-- as the native dummy, never as a caller-provided slice.
inductive Role where
  | fixed | named | empty | elements (count : Nat)
  deriving DecidableEq

def role (s : Scheme) (v : View) (i : Nat) (name : String) : Role :=
  if s.rest != some i then .fixed
  else if v.call.args.any (·.label == some name) then .named
  else if v.count == 0 then .empty else .elements v.count

def supplies (d : Declaration) (src : Invocation) (v : View) (p : Site) (a : Operands) :=
  ∃ f, prepare d v.call = some f ∧
    Routed {f with source := src.printed} p d.runtime a d.runtime.key

theorem arity {d src v p a} (ok : supplies d src v p a) :
    d.runtime.inputs.length = a.args.length := by
  obtain ⟨_,_,ready⟩ := ok
  exact Fold.arity ready

theorem ordinary {d src p a hints} :
    supplies d src ⟨src,hints,0⟩ p a ↔ Fold.supplies d src p a := by
  have text {f : Frame} (ok : prepare d src = some f) : f.source = src.printed := by
    unfold prepare at ok
    simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    rcases ok with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩
    rfl
  constructor
  · rintro ⟨f,ok,ready⟩
    refine ⟨f,ok,?_⟩
    rw [← text ok] at ready
    exact ready
  · rintro ⟨f,ok,ready⟩
    refine ⟨f,ok,?_⟩
    rw [← text ok]
    exact ready

end Production.Standard.General.Source.Sequence.Fold.Variadic

