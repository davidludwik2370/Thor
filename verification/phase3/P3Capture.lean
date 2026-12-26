import P3Types

/- Caller metadata comes from source syntax, before substitution, constant
   folding or specialization. Unsupported printers return none rather than
   synthesizing text from a computed value or a generated identifier. -/
namespace Production.Standard.Calls
open PartC
set_option autoImplicit false

namespace Capture

def binary := ["+", "-", "*", "/", "%", "<", ">", "<=", ">=", "==", "!=", "&&", "||"]

-- The parser has already matched the delimiters. Only parenthesized
-- groups and argument lists descend, so raw byte length bounds depth.
def render : Nat → List Node → Option String
  | 0,_ => none
  | n+1,xs => do
    let (text,pending) ← xs.foldlM (fun (s,need) x => do
      let t := x.text
      if t == "(" then
        let fields ← (arguments x.body).mapM (render n)
        return (s ++ "(" ++ String.intercalate ", " fields ++ ")",false)
      if need && ["-","+","!"].contains t then return (s ++ t,true)
      if !need && binary.contains t then return (s ++ " " ++ t ++ " ",true)
      if !need && t == "." then return (s ++ t,true)
      guard (need && (x.id || ["true","false","int"].contains t ||
        (Blocks.number (ThorFrontResolve.spelling t)).isSome))
      return (s ++ t,false)) ("",true)
    guard (!pending)
    return text

def stringValue (s : String) : Value := ⟨"string",ThorFrontResolve.spelling s,[]⟩

-- Line is one-based, from the invocation in the original file. The
-- interpreter exposes only line here, through an explicit int conversion.
-- The payload is a logical observation, not a native struct byte layout.
def observation (raw : ThorInput.Bytes) (p : Site) (key : String)
    (written : List (List Node)) : Capture → Option Value
  | .argument i => do
    let some part := written[i]? | return stringValue ""
    return stringValue (← render (raw.length+1) part)
  | .call => do
    let args ← written.mapM (render (raw.length+1))
    return stringValue (key ++ "(" ++ String.intercalate ", " args ++ ")")
  | .location => do
    guard (p.2.1 < raw.length)
    let line := 1 + (raw.take p.2.1).count 10
    return ⟨Detail.position.name,(Pilot.encode (BitVec.ofNat 64 line)).bits,[]⟩

end Capture
end Production.Standard.Calls
