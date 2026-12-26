import ThorFamilyFull

open ThorScalar ThorSharedRoute ThorSharedOutput
set_option maxRecDepth 64000
set_option maxHeartbeats 50000000

-- Check the type at each public boundary. In particular neither successful
-- review nor reader agreement nor an observed build may be an input.
example {lib f} (ok : admissible lib f) :
    ThorFamilyPacket.tree lib f = true := ThorFamilyFull.tree ok

example {lib f w} (ok : admissible lib f)
    (size : (text .thor lib f).length ≤ 65536) (files : present w (text .thor lib f))
    (salt es slot d) :
    build lib salt es slot w d = buildWith ThorFamily.prepare lib salt es slot w d :=
  (ThorFamilyFull.sameBuild ok size files salt es slot d).1

example {lib f w d salt} (ok : admissible lib f)
    (size : (text .thor lib f).length ≤ 65536) (files : present w (text .thor lib f))
    (managed : ThorIndexPublish.Tracked scope d) (prefixOK : validSalt salt)
    (W : Type) (es slot h) : Preserved lib f W salt es slot w d h :=
  ThorFamilyFull.transfer ok size files managed prefixOK W es slot h

example {d salt} (managed : ThorIndexPublish.Tracked scope d) (prefixOK : validSalt salt)
    (W : Type) (w es slot) :
    ThorBoundary.Correct (ThorFamily.programs W) (ThorFamily.outputModel W salt)
      (ThorSharedPilot.translate w d salt es slot) :=
  ThorFamilyFull.correct managed prefixOK W w es slot

example {lib f salt w d} (ok : admissible lib f)
    (size : (text .thor lib f).length ≤ 65536) (files : present w (text .thor lib f))
    (prefixOK : validSalt salt) (es slot raw args) :
    ThorSharedPilot.replay lib salt (text .thor lib f) raw args = true ↔
      ∃ c final, build lib salt es slot w d = some (c,final) ∧
        c.2.1 = args ∧ consumeDir c final = some raw :=
  ThorFamilyFull.replay_iff ok size files prefixOK es slot raw args

example (lib salt s raw args) :
    ThorSharedPilot.replay lib salt s raw args = ThorFamily.replay lib salt s raw args :=
  ThorFamilyFull.sameReplay lib salt s raw args

def sample (lib : Bool) : File :=
  ⟨ascii (if lib then "table" else "main"),ascii "contract",ascii "x",
    [⟨ascii "x0",ascii "0",45⟩,⟨ascii "export",ascii "999999999",43⟩]⟩

def compareBoth (lib : Bool) (salt s output : Bytes) (args : List String) (want : Bool) : IO Unit := do
  let a := ThorSharedPilot.replay lib salt s output args
  let b := ThorFamily.replay lib salt s output args
  unless a == want && b == want do
    throw <| IO.userError s!"replay: lib={lib}, {s.length} bytes, expected {want}, got {a}/{b}"

#eval show IO Unit from do
  let salt := ascii "09abcdef3210"
  for lib in [false,true] do
    let f := sample lib
    let s := text .thor lib f
    let out := full salt lib f
    let args := (command lib).2.1
    compareBoth lib salt s out args true
    compareBoth lib salt s out (command (!lib)).2.1 false
    compareBoth lib salt s out (args ++ ["-file"]) false
    compareBoth lib salt s (out.dropLast) args false
    compareBoth lib (ascii "09abcdef3211") s out args false
    compareBoth lib [] s (full [] lib f) args false
    compareBoth lib salt (s.dropLast) out args false
    compareBoth lib salt (text .odin lib f) out args false
    let a::b::_ := f.steps | throw <| IO.userError "empty sample"
    let g := {f with steps := [a,{b with op := 42}]}
    compareBoth lib salt (text .thor lib g) out args false
    compareBoth lib salt (text .thor lib g) (full salt lib g) args true
    for bad in [{f with steps := []}, {f with steps := [a,a]}, {f with symbol := f.param},
        {f with steps := [{a with literal := ascii "00"}]}, {f with steps := [{b with op := 47}]}] do
      if admissible lib bad then throw <| IO.userError "bad input entered grammar"
      compareBoth lib salt (text .thor lib bad) (full salt lib bad) args false
    -- A valid large identifier crosses the delivery limit without changing
    -- the number of expressions or the mandatory review result.
    for n in [65535,65536,65537] do
      let huge := {f with symbol := List.replicate (n - (s.length - f.symbol.length)) 102}
      let src := text .thor lib huge
      unless src.length == n && admissible lib huge && ThorFamilyPacket.tree lib huge do
        throw <| IO.userError s!"review changed at {n}"
      compareBoth lib salt src (full salt lib huge) args (n ≤ 65536)
