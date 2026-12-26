import ThorFamily

deriving instance DecidableEq for ThorInput.Edit
deriving instance DecidableEq for ThorSharedRender.View

open ThorScalar ThorSharedPilot ThorSharedRoute ThorSharedRender ThorSharedOutput
set_option maxRecDepth 64000
set_option maxHeartbeats 50000000

def salt := ascii "09abcdef3210"
def project (lib : Bool) (s : Bytes) :=
  prepare true (key lib) (input s)

def agree (lib : Bool) (s : Bytes) : Bool :=
  let a := ThorSharedRender.packet true (key lib) (input s)
  a.isSome && a == ThorFamily.project (key lib) (input s)

-- Anchor the comparison in kernel reduction, separately from the general
-- induction. Include a shadowed guard and multiple binding offsets.
example : agree false (text .thor false (exampleFile false)) = true := by decide +kernel
example : agree true (text .thor true {(exampleFile true) with
    symbol := ascii "bool", param := ascii "type_of"}) = true := by decide +kernel

def checkBoth (lib : Bool) (f : File) : IO Unit := do
  let s := text .thor lib f
  let raw := full salt lib f
  let argv := (command lib).2.1
  let plan := project lib s
  unless agree lib s && ThorFamily.replay lib salt s raw argv &&
      ThorFamily.qualified lib salt raw == shadowed f do
    throw <| IO.userError s!"shared projection {repr f}"
  unless plan == some (expected lib f) do throw <| IO.userError s!"bad plan {repr f} {repr plan}"
  unless prepare false (key lib) (input s) == plan do throw <| IO.userError "dispatcher"
  unless replay lib salt s raw argv do throw <| IO.userError s!"replay {repr f}"
  unless inspect salt lib (shadowed f) raw == some (text .odin lib f) do
    throw <| IO.userError "target reader"
  if (inspect salt lib (!(shadowed f)) raw).isSome then throw <| IO.userError "qualification"
  for bad in [argv ++ ["-file"], argv.reverse, argv.drop 1, (command (!lib)).2.1,
              argv.filter (· != "-collection:thor=runtime")] do
    if replay lib salt s raw bad || ThorFamily.replay lib salt s raw bad then throw <| IO.userError "wrong driver"
  for bad in [[], ascii "1234", ascii "00000000000z", ascii "0123456789ABC"] do
    if compare lib bad s (full bad lib f) || ThorFamily.replay lib bad s (full bad lib f) argv then throw <| IO.userError "malformed salt"
  for bad in [raw.dropLast, raw ++ [10], text .odin lib f, raw.drop 1, s,
              header lib f ++ rows .odin lib f.param f.steps ++ trailer salt] do
    if compare lib salt s bad || ThorFamily.replay lib salt s bad argv || (inspect salt lib (shadowed f) bad).isSome then
      throw <| IO.userError "partial target"

-- Force multi-digit names and literals, all three operators and a
-- varying number of spans. This exercises the calculation, independently
-- of the two concrete proofs in ThorSharedPilot.
def series (lib : Bool) (n : Nat) : File :=
  { exampleFile lib with steps := (List.range n).map fun i =>
      ⟨ascii ("v" ++ toString i),ascii (toString (9+i)),
       if i % 3 == 0 then 43 else if i % 3 == 1 then 45 else 42⟩ }

#eval show IO Unit from do
  for localOnly in [false,true] do
    let some ts := ThorFrontLex.scan (ThorInput.word "@(export)\nitem") 0
      | throw <| IO.userError "export tokens"
    let some (priv,t::_) := ThorFrontCatalog.declVisibility localOnly ts
      | throw <| IO.userError "export visibility"
    unless priv == localOnly && ThorFrontRead.tok t "item" do
      throw <| IO.userError "export changed file visibility"
  for lib in [false,true] do
    let f := exampleFile lib
    checkBoth lib f
    for n in [1,2,3,4,8,16,32,64,80,100,128] do
      let family := series lib n
      let src := text .thor lib family
      unless admissible lib family && agree lib src &&
          ThorFamily.prepare (key lib) (input src) == some (expected lib family) do
        throw <| IO.userError s!"wrong edit plan at length {n} in object mode {lib}"
    checkBoth lib {f with param := ascii "type_of"}
    checkBoth lib {f with symbol := ascii "other", steps :=
      [⟨ascii "total",ascii "999999999",43⟩, ⟨ascii "next",ascii "0",45⟩,
       ⟨ascii "type_of",ascii "19",42⟩]}
    for keyName in ["bool","string","unreachable","rawptr","any","export","type_of"] do
      let x := ascii keyName
      for file in [{f with symbol := x}, {f with param := x},
          {f with steps := [⟨x,ascii "1",45⟩]}, {f with pkg := if lib then x else f.pkg}] do
        unless admissible lib file && agree lib (text .thor lib file) do
          throw <| IO.userError s!"identifier mismatch {repr file}"
    let raw := full salt lib f
    let other := {f with param := ascii "b"}
    if replay lib salt (text .thor lib other) raw (command lib).2.1 then
      throw <| IO.userError "stale source"
    if compare (!lib) salt (text .thor lib f) raw then throw <| IO.userError "wrong mode"
  let s := "package calc\n@(export)\nscale :: fn(a: int) -> int {\n    one :> 9 - a\n    two :> 12 * one\n    two\n}\n"
  unless (project true (ascii s)).isSome do throw <| IO.userError "export"
  for (original, replacement) in [("export","something"),("export","export,other"),("a: int","a: ^int"),
      ("-> int","-> bool"),("9 - a","a - 9"),("9 - a","9 - missing"),("9 - a","9.1 - a"),
      ("9 - a","9 / a"),("9 - a","get(a)"),("one :>","one :="),("one :>","one ~:>"),
      ("12 * one","12 * a"),("    two\n","    one\n"),("fn(","proc(")] do
    let changed := s.replace original replacement
    if changed == s || (project true (ascii changed)).isSome ||
        (ThorFamily.project (key true) (input (ascii changed))).isSome then
      throw <| IO.userError s!"unexpected plan {changed}"

  for lib in [true,false] do
    let f := series lib 4
    let ts := ThorFamilyLex.packet lib f
    unless (ThorFamilyPlan.readPlan lib 5 ts).isSome &&
        (ThorFamilyPlan.readPlan lib 4 ts).isNone do throw <| IO.userError "row fuel"
    let some v := ThorFamily.project (key lib) (input (text .thor lib f))
      | throw <| IO.userError "missing view"
    let e::es := v.edits | throw <| IO.userError "missing declaration edits"
    for wrong in [{v with edits := es}, {v with edits := v.edits.reverse},
        {v with edits := e::e::es}, {v with edits := v.edits.dropLast},
        {v with start := v.start+1}, {v with pivot := v.pivot+1},
        {v with edits := {e with stop := e.stop+1}::es}, {v with qual := !v.qual},
        {v with owner := v.owner+1}, {v with arg := v.result}, {v with result := v.arg}] do
      if let some out := assemble wrong then
        if (inspect salt lib out.qual (write salt out)).isSome then
          throw <| IO.userError "accepted changed view"
    for n in [65535,65536,65537] do
      let count := n - (text .thor lib f).length
      let wide := {f with symbol := List.replicate (count + f.symbol.length) 65}
      let src := text .thor lib wide
      unless src.length == n && admissible lib wide &&
          ThorFamily.replay lib salt src (full salt lib wide) (command lib).2.1 == (n ≤ 65536) do
        throw <| IO.userError s!"size boundary {n}"
