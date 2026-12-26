import P3GeneralLexicalCases
import P3GeneralFieldCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 180000
set_option maxHeartbeats 450000000


-- Each invalid edit is also checked for its precise native source
-- diagnostic. Absence of a successful model is a weaker claim.
theorem invalidCaptures :
    [fieldChange nest_local
       "    plus :: proc(x:int) -> int {return x+1}"
       "    step := 3\n    plus :: proc(x:int) -> int {return x+step}",
     fieldChange nest_local
       "    plus :: proc(x:int) -> int {return x+1}"
       "    step :> 3\n    plus :: proc(x:int) -> int {return x+step}",
     fieldChange nest_stage
       "return N+n"
       "return value+n",
     fieldChange nest_generic
       "return v"
       "return x",
     fieldChange nest_local
       "    fmt.println(plus(4))"
       "    plus :: proc() -> int {return 0}\n    fmt.println(plus(4))",
     fieldChange nest_local
       "    fmt.println(plus(4))"
       "    fmt.println(plus(true))",
     fieldChange nest_local
       "    fmt.println(plus(4))"
       "    fmt.println(plus())",
     fieldChange nest_local
       "    fmt.println(plus(4))"
       "    fmt.println(plus(4,5))"].all
      (fun fs => (openMain fs).isNone) := by decide +kernel

theorem invalidLocalTypes :
    [fieldChange nest_local
       "return x+1"
       "return false",
     fieldChange nest_forward
       "return x+1"
       "return y+1",
     fieldChange nest_generic
       "fmt.println(f(int,4),f(bool,true))"
       "fmt.println(g(2))",
     fieldChange nest_inner
       "return g(n)"
       "return g(false)",
     fieldChange nest_sibling
       "return g(x)+1"
       "return g(false)+1",
     fieldChange nest_const
       "N :: 4"
       "N := 4",
     fieldChange nest_generic
       "g :: proc(v:T)"
       "g :: proc(v:Z)",
     fieldChange nest_nested
       "fmt.println(f(1))"
       "fmt.println(g(1))"].all
      (fun fs => (openMain fs).isNone) := by decide +kernel

theorem invalidLocalBodies :
    [fieldChange nest_stage
       "return g(value)"
       "return g(false)",
     fieldChange nest_mixedcap
       "return N + y"
       "return N + unknown",
     fieldChange nest_callback
       "return x+N"
       "return false",
     fieldChange nest_signed
       "return int(x)"
       "return int(x,x)",
     fieldChange nest_shaden
       "return N+1"
       "return undeclared",
     fieldChange nest_local
       "    fmt.println(plus(4))"
       "    _ = plus(4)\n    broken :: proc() -> int { return missing }",
     fieldChange nest_local
       "    fmt.println(plus(4))"
       "    _ = plus(4)\n    broken :: proc() -> int { return false }",
     fieldChange nest_compound
       "K :: 3"
       "K :: missing"].all
      (fun fs => (openMain fs).isNone) := by decide +kernel

-- Mixing calls with the same local body in different enclosing
-- instances cannot collapse them, including through a callback.
theorem wrongEnclosures :
    let emits := fun fs rows => confirm api requested host (input fs .build) 4800 = some (printed rows)
    ¬emits nest_stage ["5 5"] ∧ ¬emits nest_childstage ["10 10"] ∧
    ¬emits nest_twolevels ["16 16"] ∧ ¬emits nest_keymatch ["-4 -4"] ∧
    ¬emits nest_callback ["4 4"] ∧ ¬emits nest_dispatch ["8 8 8"] ∧
    ¬emits nest_shadow ["9 9"] ∧ ¬emits nest_defer ["1","2"] ∧
    ¬emits nest_counter ["1 2"] ∧ ¬emits nest_width ["16777217 16777217 16777219"] ∧
    ¬emits nest_signed ["-4 4 -1 0"] := by decide +kernel

-- The fixed reference evaluates the same enclosing integer through
-- a pure procedure. The shipped checker still leaves this unresolved.
def pureLocal := fieldChange nest_bridge "add :: proc" "add :: fn"
def pureDirect := fieldChange pureLocal "#run add" "add"

theorem capturedInteger :
    Obligations pureLocal (printed ["5 8"]) ∧
    Obligations pureDirect (printed ["5 8"]) := by
  exact ⟨fromFiles (n := 4800) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    fromFiles (n := 4800) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

-- An inner type can shadow an outer witness. The enclosing slots
-- cannot specialize the child's own generic or vice versa.
private def isolation : Option Bool := do
  let hs ← table host (input nest_keymatch .build)
  let outer ← hs.lookup "outer"
  let s := outer.head.key.1
  let a := ("N",Value.mk "int" [3] [])
  let b := ("M",Value.mk "int" [6] [])
  let up := enclosing (s,[a,b])
  let tagged := {outer with head := {outer.head with key := (s,up)}}
  let net := Lexical.roots [(outer.symbol,tagged)]
  let k := (s,[("$T",Value.mk "bool" [] [])] ++ up)
  let own := ("$T",Value.mk "int" [] [])
  let far := ("$T",Value.mk "bool" [] [])
  return ((Lexical.lookup net k).isSome &&
    (Lexical.lookup net (s,up.reverse)).isNone &&
    (Lexical.lookup net (s,up ++ up)).isNone &&
    (Lexical.lookup net (s,up.drop 1)).isNone &&
    (Lexical.lookup net (s,[a,b])).isNone &&
    (Lexical.lookup net (("other.thor",0,1),up)).isNone &&
    (localKey tagged (s,up.reverse)).isNone &&
    boundType (s,own :: enclosing (s,[far])) "T" == some own.2 &&
    boundType (s,enclosing (s,enclosing (s,[far]))) "T" == some far.2 &&
    (boundType k "TT").isNone)

theorem wrongOuterKey : isolation = some true := by decide +kernel

-- Give the same nested declaration two catalogues with different
-- meanings for T. Wrong-order and absent-candidate checks distinguish
-- selecting a context from picking the first matching source span.
private def layoutSelection : Option Bool := do
  let hs ← table host (input nest_keymatch .build)
  let h ← hs.lookup "outer"
  let s := h.head.key.1
  let mk := fun ty label =>
    {h with
      head := {h.head with key := (s,enclosing (s,[("$T",Value.mk label [] [])]))}
      catalogue := {h.catalogue with names := [("T",ty)]}}
  let left := mk Calls.Ty.int "int"
  let right := mk Calls.Ty.bool "bool"
  let items := [(h.symbol,left),(h.symbol,right)]
  let get := fun table (w : Header) =>
    (RecordDelivery.catalogueAt table ⟨w.head,.list []⟩).bind (·.names.lookup "T")
  return (get items right == some .bool &&
    get items.reverse left == some .int &&
    (get items.tail left).isNone && (get items.reverse.tail right).isNone)

theorem distinctLayouts : layoutSelection = some true := by decide +kernel

theorem integerLimits :
    Resolved.Core.truncateWord (Rat.ofInt (2^63)) = none ∧
    Resolved.Core.truncateWord (Rat.ofInt (-(2^63)-1)) = none ∧
    Resolved.Core.truncateWord (Rat.ofInt (-(2^63))) = some (BitVec.ofInt 64 (-(2^63))) ∧
    Resolved.Core.truncateWord (Rat.ofInt (2^63-1)) = some (BitVec.ofInt 64 (2^63-1)) ∧
    Resolved.Core.truncateWord ((-11 : Rat)/3) = some (BitVec.ofInt 64 (-3)) := by
  decide +kernel

end Production.Standard.General.Reference.Surface.Tests
