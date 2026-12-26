import P3Promotion

namespace Production.Standard.Calls.Parallel
open PartC
set_option autoImplicit false

-- The address of a local field is its declaration and byte offset, not
-- a saved copy of the record. For an indexed destination capture the
-- actual window now, including its generation and its checked bounds.
structure Destination where
  want : Option Ty
  capture : List Step
  commit : Step
  errors : List Cause := []

def component (types : Catalogue) : Ty → List Node → Option Field
  | .record s,dot::key::rest => do
    guard (dot.text == "." && key.id)
    let field ← (← types.fields s).find? (·.key == key.text)
    if rest.isEmpty then return field
    let more ← component types field.ty rest
    return {more with offset := field.offset + more.offset}
  | _,_ => none

def resolve (c : Check) (whole : Site) (terms : List Node) : Option Destination := do
  let p ← region terms
  let name::tail := terms | none
  if name.text == "_" && tail.isEmpty then return ⟨none,[],.discard,[]⟩
  if let some addr := Zip.address c (expr c c.here.weight) p terms then
    return ⟨some .int,addr,.store p,[]⟩
  if let idx::rev := terms.reverse then
    if idx.text == "[" then
      let base ← expr c c.here.weight rev.reverse
      guard (base.ty == some .slice)
      let place ← itemPlace c (expr c c.here.weight) p base.code idx.body
      return ⟨some .int,place.capture,.store (if c.here.pureFn then whole else p),[]⟩
  let v ← c.locals.lookup name.text
  guard (v.member.isSome || !Owners.parameterSlot c.here v.atName)
  let errors := Promotion.writes c.here v p
  if tail.isEmpty then
    let commit := match v.member with
      | some field => Step.patch p v.atName field
      | none => Step.bind p v.atName
    return ⟨some v.ty,[],commit,errors⟩
  let field ← component c.catalogue v.ty tail
  return ⟨some field.ty,[],.patch p v.atName (Promotion.within v field),errors⟩

def prepare (dst : List Destination) (rhs : List (List Step)) : List Step :=
  dst.flatMap Destination.capture ++ rhs.flatten ++
    [.arrange (dst.map fun d => !d.capture.isEmpty)] ++ dst.map Destination.commit

theorem phases (dst : List Destination) (rhs : List (List Step)) :
    (prepare dst rhs).take ((dst.flatMap Destination.capture).length + rhs.flatten.length) =
      dst.flatMap Destination.capture ++ rhs.flatten ∧
    (prepare dst rhs).drop ((dst.flatMap Destination.capture).length + rhs.flatten.length + 1) =
      dst.map Destination.commit := by
  let prefixCode := dst.flatMap Destination.capture ++ rhs.flatten
  have size : (dst.flatMap Destination.capture).length + rhs.flatten.length =
      prefixCode.length := List.length_append.symm
  rw [size]
  unfold prepare
  rw [List.append_assoc _ [_] _]
  change (prefixCode ++ _).take prefixCode.length = prefixCode ∧
    (prefixCode ++ _).drop (prefixCode.length+1) = _
  simp

end Production.Standard.Calls.Parallel
