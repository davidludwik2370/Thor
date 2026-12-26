import RustPaths

/- Lexical candidates for external modules and literal file inclusions.
   The surrounding Rust frontend still owes active-item selection, macro
   expansion and typing. This is not a decision of source validity. -/
namespace Independent.RustItems
open Cargo (Bytes)
set_option autoImplicit false

private inductive Mode where
  | code (word : List Char)
  | line
  | block (depth : Nat)
  | quoted (value : List Char)
  | rawStart (hashes : Nat)
  | raw (hashes : Nat)
  | close (hashes remaining : Nat)

private def emit (word : List Char) (prev : List String) : List String :=
  if word.isEmpty then prev else String.ofList word.reverse :: prev

private def wordChar (c : Char) := c.isAlphanum || c == '_' || c.toNat > 127

-- Structural recursion consumes source characters, including nested
-- comments and strings. Raw strings are opaque, never literal paths.
private def lex : List Char → Mode → List String → Option (List String)
  | [], .code w, acc => some (emit w acc).reverse
  | [], .line, acc => some acc.reverse
  | [], _, _ => none
  | '\n' :: xs, .line, acc => lex xs (.code []) acc
  | _ :: xs, .line, acc => lex xs .line acc
  | '/' :: '*' :: xs, .block n, acc => lex xs (.block (n+1)) acc
  | '*' :: '/' :: xs, .block 0, acc => lex xs (.code []) acc
  | '*' :: '/' :: xs, .block (n+1), acc => lex xs (.block n) acc
  | _ :: xs, .block n, acc => lex xs (.block n) acc
  | '\\' :: ch :: xs, .quoted w, acc => lex xs (.quoted (ch :: '\\' :: w)) acc
  | '"' :: xs, .quoted w, acc =>
    lex xs (.code []) (RustSegment.quote (String.ofList w.reverse) :: acc)
  | ch :: xs, .quoted w, acc => lex xs (.quoted (ch :: w)) acc
  | '#' :: xs, .rawStart n, acc => lex xs (.rawStart (n+1)) acc
  | '"' :: xs, .rawStart n, acc => lex xs (.raw n) acc
  | c :: xs, .rawStart 1, acc =>
    if wordChar c then lex xs (.code [c,'#','r']) acc else none
  | _ :: _, .rawStart _, _ => none
  | '"' :: xs, .raw 0, acc => lex xs (.code []) ("<raw>" :: acc)
  | '"' :: xs, .raw n, acc => lex xs (.close n n) acc
  | _ :: xs, .raw n, acc => lex xs (.raw n) acc
  | '#' :: xs, .close _ 1, acc => lex xs (.code []) ("<raw>" :: acc)
  | '#' :: xs, .close n left, acc => lex xs (.close n (left-1)) acc
  | '"' :: xs, .close n _, acc => lex xs (.close n n) acc
  | _ :: xs, .close n _, acc => lex xs (.raw n) acc
  | '/' :: '/' :: xs, .code w, acc => lex xs .line (emit w acc)
  | '/' :: '*' :: xs, .code w, acc => lex xs (.block 0) (emit w acc)
  | '\'' :: '\\' :: _ :: '\'' :: xs, .code w, acc => lex xs (.code []) ("<char>" :: emit w acc)
  | '\'' :: _ :: '\'' :: xs, .code w, acc => lex xs (.code []) ("<char>" :: emit w acc)
  | '#' :: xs, .code ['r'], acc => lex xs (.rawStart 1) acc
  | '#' :: xs, .code ['r','b'], acc => lex xs (.rawStart 1) acc
  | '"' :: xs, .code ['r'], acc => lex xs (.raw 0) acc
  | '"' :: xs, .code ['r','b'], acc => lex xs (.raw 0) acc
  | '"' :: xs, .code w, acc => lex xs (.quoted []) (emit w acc)
  | c :: xs, .code w, acc =>
    if wordChar c then lex xs (.code (c :: w)) acc
    else if c.isWhitespace then lex xs (.code []) (emit w acc)
    else lex xs (.code []) (String.singleton c :: emit w acc)

structure Child where
  name : String
  explicit : Option String
  deriving Repr, BEq

structure Items where
  modules : List Child := []
  embeds : List String := []
  deriving Repr, BEq

private def literal (s : String) : Option String := do
  let '"' :: tail := s.toList | none
  guard (tail.getLast? == some '"' && !tail.contains '\\')
  return String.ofList tail.dropLast

-- The only supported outer attribute on an external module is one
-- literal #[path]. Never silently drop a conditional selection.
private def child (n : String) (history : List String) : Option Child := do
  guard (RustSegment.localName n)
  let prev := match history with
    | "pub" :: xs | ")" :: "crate" :: "(" :: "pub" :: xs
      | ")" :: "super" :: "(" :: "pub" :: xs | ")" :: "self" :: "(" :: "pub" :: xs => xs
    | xs => xs
  match prev with
  | "]" :: path :: "=" :: "path" :: "[" :: "#" :: rest =>
    guard (rest.head? != some "]")
    return ⟨n,some (← literal path)⟩
  | "]" :: _ | ")" :: _ => none
  | _ => return ⟨n,none⟩

private def collect : List String → List String → Nat → Items → Option Items
  | [], _, 0, acc => some {modules := acc.modules.reverse, embeds := acc.embeds.reverse}
  | [], _, _, _ => none
  | "#" :: "!" :: "[" :: lint :: "(" :: _ :: ")" :: "]" :: xs, [], 0, acc =>
    if ["forbid","allow","warn","deny"].contains lint then collect xs [] 0 acc else none
  | "mod" :: n :: ";" :: xs, prev, 0, acc =>
    match child n prev with
    | none => none
    | some c => collect xs [] 0 {acc with modules := c :: acc.modules}
  | "mod" :: _ :: ";" :: _, _, _, _ => none
  | "include_str" :: "!" :: "(" :: path :: ")" :: xs, _, depth, acc
    | "include_bytes" :: "!" :: "(" :: path :: ")" :: xs, _, depth, acc =>
    match literal path with
    | none => none
    | some file => collect xs [")"] depth {acc with embeds := file :: acc.embeds}
  | "include_str" :: "!" :: _, _, _, _ | "include_bytes" :: "!" :: _, _, _, _
    | "include" :: "!" :: _, _, _, _ => none
  | "{" :: xs, _, depth, acc => collect xs [] (depth+1) acc
  | "}" :: xs, _, depth+1, acc => collect xs [] depth acc
  | "}" :: _, _, 0, _ => none
  | ";" :: xs, _, depth, acc => collect xs [] depth acc
  | tok :: xs, prev, depth, acc =>
    collect xs (if depth == 0 then tok :: prev else []) depth acc

def tokens (bs : Bytes) : Option (List String) := do
  let some src := String.fromUTF8? ⟨bs.toArray.map UInt8.ofNat⟩ | none
  guard (bs.all (· < 256))
  lex src.toList (.code []) []

def inspect (bs : Bytes) : Option Items := do
  let items ← tokens bs
  collect items [] 0 {}

end Independent.RustItems
