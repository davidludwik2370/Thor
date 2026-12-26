import ThorFamilyFrontend

/- Exercise the general reader at its own boundary, before alignment
   or emission. Packet mutations differ from source syntax errors. -/
open ThorScalar
open ThorFamilyParse (raw)
open ThorFamilyWire (packet)
open ThorFamilyReader (syntaxData file)
set_option maxRecDepth 64000
set_option maxHeartbeats 50000000

def fixture (lib : Bool) : File :=
  ⟨ascii (if lib then "table" else "main"),ascii "fold",ascii "set",
   [⟨ascii "f",ascii "0",42⟩,⟨ascii "type_of",ascii "999999999",45⟩,
    ⟨ascii "f1_",ascii "3",43⟩]⟩

-- Check the statement of each interface without precomputing a tree.
example {lib f} (ok : admissible lib f) :
    ThorSemanticSites.openFile "pilot.thor" (raw lib f) = some (file lib f) :=
  (ThorFamilyReader.total ok ThorFamilyFrontend.mode).1

example (lib : Bool) :
    ThorFamilyPacket.tree lib (fixture lib) = true := by
  rw [ThorFamilyFrontend.equivalent (by cases lib <;> decide +kernel)]
  cases lib <;> decide +kernel

def verify (lib : Bool) (f : File) : IO Unit := do
  let src := raw lib f
  let some (p,d) := ThorSemanticScope.readFile "pilot.thor" src
    | throw <| IO.userError "reader rejected an admitted source"
  unless admissible lib f && decide ((p,d) = syntaxData lib f) do
    throw <| IO.userError "reader and predicted packet disagree"
  let w := p.input.raw
  let n := f.steps.length
  let owner := if lib then 5 else 3
  unless w.length == (if lib then 17 else 21) + 5*n &&
      p.input.mutableRows == (List.range n).map (fun i => owner+10+i*5) &&
      d.immutables.length == n && d.dos.isEmpty && d.comments.isEmpty &&
      p.separators.length == n + (if lib then 1 else 2) &&
      p.input.features.map (·.tag) == ["ImplicitReturn","PureFunction"] do
    throw <| IO.userError "wrong rows, declaration order, metadata or feature order"
  for i in [:n] do
    let j := owner+10+i*5
    let some r := w[j]? | throw <| IO.userError "missing declaration"
    let some v := w[j+4]? | throw <| IO.userError "missing predecessor"
    let some (_,lo,hi) := p.separators[i+1]? | throw <| IO.userError "missing separator"
    unless r.kind == "Declaration" && r.parent == some (owner+9) && v.parent == some (j+2) &&
        v.kind == "Ident" && d.immutables[i]? == some r.span &&
        ThorIndexRoute.field src (lo,hi) == [62] && p.edits[i]? == some (lo,hi,"=") do
      throw <| IO.userError s!"wrong edges, spans or immutable edit at {i}"
  unless ThorFrontResolve.valid src w do throw <| IO.userError "invalid raw layout"

def mutations (lib : Bool) : IO Unit := do
  let f := fixture lib
  let src := raw lib f
  let p := packet lib f
  let obs := (file lib f).table
  let j := if lib then 15 else 13
  let w := p.input.raw
  let some binary := w[j+2]? | throw <| IO.userError "missing binary row"
  let some right := w[j+4]? | throw <| IO.userError "missing right-hand name"
  let some arg := w[j+3]? | throw <| IO.userError "missing literal"
  let some (a,b,c) := p.separators[1]? | throw <| IO.userError "missing separator"
  unless ThorFrontParse.checks src p obs do throw <| IO.userError "good observation refused"
  let withRows := fun rs => {p with input := {p.input with raw := rs}}
  let bad := [
    withRows (w.set (j+2) {binary with op := "+"}),
    withRows (w.set (j+2) {binary with wire := {binary.wire with roles := binary.wire.roles.reverse}}),
    withRows (w.set (j+4) {right with parent := some (j+1)}),
    withRows (w.set (j+4) {right with name := "stale"}),
    withRows (w.set (j+3) {arg with span := (arg.span.1,arg.span.2+1)}),
    withRows ((w.set (j+3) right).set (j+4) arg),
    withRows w.dropLast,
    {p with input := {p.input with features := p.input.features.reverse}},
    {p with input := {p.input with mutableRows := p.input.mutableRows.tail}},
    {p with input := {p.input with promoted := [j]}},
    {p with separators := p.separators.set 1 (a,b+1,c+1)},
    {p with separators := p.separators.reverse},
    {p with edits := p.edits.reverse},
    {p with edits := p.edits.dropLast},
    {p with extras := [((1,2),"private","true")]}]
  for q in bad do
    if ThorFrontParse.checks src q obs then throw <| IO.userError "changed packet accepted"
  if ThorFrontParse.checks src p obs.reverse then throw <| IO.userError "wrong observation order"
  for mode in [("pilot.odin", false),("pilot.thor",true),(".thor",false)] do
    if (ThorFrontParse.forFile mode.1 mode.2 src).isSome then throw <| IO.userError "wrong source mode"
  -- These remain meaningful source edits, even when both programs parse.
  -- Equal-width decimal literals deliberately share a syntax packet.
  -- Semantic clients must read the literal from the current source.
  let edited := src.set binary.span.1 55
  let some opened := ThorSemanticSites.openFile "pilot.thor" edited
    | throw <| IO.userError "literal replacement refused"
  unless ThorFrontParse.agrees edited p &&
      ThorSemanticSites.bytesAt opened (j+3) == [55] &&
      ThorSemanticSites.bytesAt (file lib f) (j+3) == [48] do
    throw <| IO.userError "literal came from stale source"
  for edited in [src.set b 61, src.set right.span.1 83,
                 [10] ++ src, src ++ [10]] do
    if ThorFrontParse.agrees edited p then throw <| IO.userError "stale packet accepted"
  for invalid in [src ++ [256], src.take binary.span.1, src ++ [125], src.eraseIdx b] do
    if (ThorFrontParse.derive invalid).isSome then throw <| IO.userError "malformed syntax accepted"

#eval show IO Unit from do
  for lib in [false,true] do
    mutations lib
    for n in [1,2,3,15,32,129] do
      let steps := (List.range n).map fun i =>
        ⟨ascii ("v" ++ toString i),ascii (toString i),([42,43,45] : List UInt8)[i%3]!⟩
      verify lib {fixture lib with steps}
    for sym in ["bool","unreachable","f","set","f123","type_of","string"] do
      verify lib {fixture lib with symbol := ascii sym, param := ascii "arg", steps :=
        [⟨ascii "out_",ascii "999999999",43⟩]}
    let short := {fixture lib with symbol := []}
    let k := (raw lib short).length
    for len in [65535,65536,65537] do
      let large := {short with symbol := List.replicate (len-k) 65}
      unless (raw lib large).length == len do throw <| IO.userError "wrong boundary fixture"
      -- The reader theorem has no delivery-size premise.
      verify lib large
