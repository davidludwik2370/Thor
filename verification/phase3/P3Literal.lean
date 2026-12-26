/- Paths are either raw strings or JSON strings, as in lower::unquote.
   Keep the parser reducible in the kernel. Use characters for decoding
   only, never as byte offsets for diagnostics. -/
namespace Production.Literal
set_option autoImplicit false

def digit (c : Char) : Option Nat :=
  let i := c.toNat
  if 48 ≤ i && i ≤ 57 then some (i - 48)
  else if 65 ≤ i && i ≤ 70 then some (i - 55)
  else if 97 ≤ i && i ≤ 102 then some (i - 87)
  else none

def unit (a b c d : Char) : Option Nat := do
  return 4096 * (← digit a) + 256 * (← digit b) + 16 * (← digit c) + (← digit d)

def escape (c : Char) : Option Char :=
  match c with
  | '"' | '/' | '\\' => some c
  | 'b' => some (Char.ofNat 8)
  | 'f' => some (Char.ofNat 12)
  | 'n' => some '\n'
  | 'r' => some '\r'
  | 't' => some '\t'
  | _ => none

def text : List Char → Option (List Char)
  | [] => none
  | ['"'] => some []
  | '"'::_::_ => none
  | '\\'::'u'::a::b::c::d::tail => do
    let u ← unit a b c d
    if 0xd800 ≤ u && u ≤ 0xdbff then
      let '\\'::'u'::w::x::y::z::rest := tail | none
      let v ← unit w x y z
      guard (0xdc00 ≤ v && v ≤ 0xdfff)
      let scalar := 0x10000 + 1024 * (u - 0xd800) + (v - 0xdc00)
      return Char.ofNat scalar :: (← text rest)
    guard (u < 0xd800 || 0xdfff < u)
    return Char.ofNat u :: (← text tail)
  | '\\'::c::tail => do return (← escape c) :: (← text tail)
  | c::tail => do
    guard (32 ≤ c.toNat)
    return c :: (← text tail)

def unquote (s : String) : Option String :=
  match s.toList with
  | '`'::rest => if rest.getLast? == some '`' then some (String.ofList rest.dropLast) else none
  | '"'::rest => (text rest).map String.ofList
  | _ => none

example : unquote "\"core:fmt\"" = some "core:fmt" := by decide +kernel
example : unquote "\"dir\\/α\\u0020β\"" = some "dir/α β" := by decide +kernel
example : unquote "\"\\uD83D\\ude80\"" = some "🚀" := by decide +kernel
example : unquote "`\\n`" = some "\\n" := by decide +kernel
example : ["\"\\uD800\"","\"\\uDC00\"","\"\\uD800\\u0041\"","\"\\uab\"",
    "\"\\u12xz\"","\"\\q\"","\"a\n\"","\"x\"x\"","\"a","\"a\\","`"].all
    (fun s => (unquote s).isNone) = true := by decide +kernel

end Production.Literal
