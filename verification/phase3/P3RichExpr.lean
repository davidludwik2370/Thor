import P3Operands

namespace Production.Standard.Calls
open PartC
set_option autoImplicit false

def textChunk (bytes : ThorInput.Bytes) : Datum :=
  .record ⟨"string",bytes,[]⟩

def deniedField (p : Site) : List Step :=
  [.push (.invalid ⟨"check","format-fields",p,[]⟩)]

def holeCode (sub : List Node → Option Expr) (h : Interpolation.Hole) :
    Option (List Step) := do
  let some spec := h.format | return deniedField h.suffixAt
  let p ← region h.value
  let v ← sub h.value
  let name ← match v.ty with
    | some .int => some "int"
    | some .bool => some "bool"
    | some (.info .text) => some "string"
    | _ => none
  if !Interpolation.allowed name spec then return deniedField p
  -- Do not treat a missing rendering rule as a type error.
  guard (name != "int" || spec.verb == 'T' || Interpolation.integral spec)
  let (loc,width) ← match h.width,spec.width with
    | none,some n => some (p,[Step.push (.number (BitVec.ofNat 64 n))])
    | some xs,none => do
      let q ← region xs
      let w ← sub xs
      pure (q,if w.ty == some .int then w.code else deniedField q)
    | _,_ => none
  return v.consume (width ++ [.format (.field p loc spec)])

def pieceCode (sub : List Node → Option Expr) : Interpolation.Piece → Option (List Step)
  | .literal bytes => some [.push (textChunk bytes)]
  | .hole h => holeCode sub h

def formatted (sub : List Node → Option Expr) (x : Node) : Option Expr := do
  let (manual,pieces) ← Interpolation.parse x
  let code ← pieces.mapM (pieceCode sub)
  return ⟨some (.info .text),code.flatten ++ [.format (.finish x.site pieces.length manual)],false⟩

end Production.Standard.Calls
