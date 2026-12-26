import ThorFamilyCoherence

open ThorScalar ThorFrontUnified
open ThorFamilyCoherence (run)
open ThorFamilyCatalog (image)
open ThorFamilyProject (project idx)
open ThorFamilyReach (key entry)
open ThorFrontProject (bodyLinks)
set_option maxRecDepth 32000
set_option maxHeartbeats 30000000

-- No input witness, assumed agreement, size or success hypothesis.
example {lib f} (h : admissible lib f) :
    ThorFamilyGraph.consistent lib f = true := ThorFamilyCoherence.holds h

example {lib f} (h : admissible lib f) (a b : Run) :
    accepts (image lib f) "input" [] a b = true ↔
      a = run lib f ∧ b = run lib f := ThorFamilyCoherence.unique h a b

example {lib f} (h : admissible lib f) :
    ThorFamilyPacket.tree lib f = (match ThorFamilyFrontend.checked lib f with
      | some (.ok _) => true
      | _ => false) := ThorFamilyCoherence.equivalent h

def sample (lib : Bool) : File :=
  ⟨ascii (if lib then "type_of" else "main"),ascii "export",ascii "x",
    [⟨ascii "X",ascii "0",43⟩,⟨ascii "x2",ascii "9",45⟩]⟩

def exercise (lib : Bool) (f : File) : IO Unit := do
  unless admissible lib f do throw <| IO.userError "invalid scalar input"
  let img := image lib f
  let actual := run lib f
  let p := project lib f
  let some links := bodyLinks p actual.data.trace (key lib f).proc |
    throw <| IO.userError "scalar body missing"
  unless links.length == 2*f.steps.length+1 &&
      links == (ThorFamilyTraversal.execution lib f).refs &&
      ThorFamilyGraph.consistent lib f && ThorFamilyCoherence.obligations lib f &&
      ThorFamilyPacket.tree lib f && accepts img "input" [] actual actual do
    throw <| IO.userError "different answers"
  unless lib || bodyLinks p actual.data.trace (entry f).proc == some [] do
    throw <| IO.userError "entry captured scalar names"
  let fuel := if lib then 2 else 3
  unless decide (ThorFrontCanonical.derive img "input" [] fuel = some actual) &&
      (ThorFrontCanonical.derive img "input" [] (fuel-1)).isNone do
    throw <| IO.userError "wrong fuel or canonical result"

def mutations (lib : Bool) : IO Unit := do
  let f := sample lib
  let img := image lib f
  let a := run lib f
  let p := project lib f
  let k := (key lib f).proc
  let rs := a.data.trace
  let o := if lib then 5 else 3
  let d := if lib then 13 else 0
  let row::tail := a.first.rows | throw <| IO.userError "missing row"
  let targets := [(47+d,(0,47+d)),(56+d,(0,26+d)),(62+d,(0,62+d)),(72+d,(0,47+d)),(78+d,(0,62+d))]
  unless row.links == targets && bodyLinks p rs k == some targets do
    throw <| IO.userError "bad hand-computed links"
  let reject := fun b => !accepts img "input" [] a b && !accepts img "input" [] b a &&
    !accepts img "input" [] b b
  -- Compare by site in the body checker, in source order in the unified one.
  let perm := {a.first with rows := {row with links := targets.reverse}::tail}
  unless ThorFrontCompose.accepts img "input" [] perm do
    throw <| IO.userError "isolated comparison unexpectedly sensitive to order"
  for bad in [perm,{a.first with rows := tail},
      {a.first with rows := {row with links := targets.set 1 (56+d,(0,47+d))}::tail},
      {a.first with rows := {row with links := targets.set 4 (78+d,(1,62+d))}::tail},
      {a.first with rows := {row with links := targets ++ targets}::tail}] do
    unless reject {a with first := bad} && reject {a with again := bad} do
      throw <| IO.userError "accepted altered body report"
  if !lib then
    let [last] := tail | throw <| IO.userError "missing main"
    let extra := {a.first with rows := [row,{last with links := targets}]}
    unless reject {a with again := extra} do throw <| IO.userError "accepted links in main"
  -- A single corrupt reply can be invisible in the byte projection. Check
  -- both projected addresses and the entire repeated query schedule.
  let changed := fun t => {a with data := {a.data with trace := t}}
  let start := if lib then 5 else 4
  let rawCount := 10
  for (n,b) in [(o+11,(o+10,o+11)),(o+14,(o+3,o+4)),(o+16,(o+15,o+16)),
      (o+19,(o+10,o+11)),(o+21,(o+15,o+16))] do
    let uses := rs.zipIdx.filter fun (t,_) => t.1 == (0,n)
    unless uses.length >= 2 do throw <| IO.userError "missing repeated use"
    for ((site,hit),j) in uses do
      unless hit == some (0,b) do throw <| IO.userError "wrong slot"
      for wrong in [none,some (1,b),some (0,b.1,b.1),some (0,b.1+1,b.2)] do
        let t := rs.set j (site,wrong)
        unless reject (changed t) do throw <| IO.userError "accepted damaged query"
        if j >= rawCount || wrong == some (0,b.1+1,b.2) then
          unless bodyLinks p t k == some targets do throw <| IO.userError "changed first slot"
        else if wrong == none || wrong == some (1,b) then
          unless (bodyLinks p t k).map List.length == some 4 do
            throw <| IO.userError "unresolved use produced a link"
  unless rs[start]?.map Prod.fst == some (0,o+11) do throw <| IO.userError "wrong body offset"
  for t in [rs.tail,rs.reverse,rs ++ rs,rs.take rawCount,rs.set start ((0,o+11),some (0,o+3,o+4))] do
    unless reject (changed t) do throw <| IO.userError "accepted partial or stale schedule"
  unless reject {a with data := {a.data with exports := []}} do
    throw <| IO.userError "accepted missing project"
  -- A second procedure sharing the key or missing body/type edges must
  -- produce failure, distinct from finding a valid empty procedure.
  let i := idx lib f
  let some proc := i.wire[o]? | throw <| IO.userError "missing procedure"
  for broken in [{i with wire := i.wire ++ [proc]}, {i with edges := []},
      {i with edges := i.edges.set o ⟨[("type",o+1)],[]⟩},
      {i with edges := i.edges.set o ⟨[("body",o+9)],[]⟩}] do
    if (bodyLinks [some broken] rs k).isSome then throw <| IO.userError "bad procedure"
  for bad in [(1,k.2),(0,k.2-1),(0,26+d)] do
    if (bodyLinks p rs bad).isSome then throw <| IO.userError "wrong location"

#eval show IO Unit from do
  for lib in [false,true] do
    let f := sample lib
    exercise lib f
    mutations lib
    for n in [1,3,17,81,129] do
      exercise lib {f with
        symbol := ascii "type_of", param := ascii "export"
        steps := (List.range n).map fun i =>
          ⟨ascii ("x_" ++ toString i),ascii (toString (i*97)),([42,43,45] : List UInt8)[i%3]!⟩}
