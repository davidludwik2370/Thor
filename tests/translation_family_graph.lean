import ThorFamilyReport

open ThorScalar ThorFrontCompose
open ThorFamilyCatalog (image)
open ThorFamilyReach (nodes key entry)
open ThorFamilyWorld (world)
open ThorFamilyReport (expected)
open ThorFrontClosure (compute)
open ThorFrontBodies (Reached)
set_option maxRecDepth 32000
set_option maxHeartbeats 30000000

-- Pin the domain of the unconditional discovery and witness claims.
example {lib f} (h : admissible lib f) :
    compute (image lib f) "input" [] 80 = some (world lib f,nodes lib f) :=
  ThorFamilyGraph.discovered h

example {lib f} (h : admissible lib f) (k) :
    Reached (world lib f) k ↔ k = key lib f ∨ (lib = false ∧ k = entry f) :=
  ThorFamilyReach.reachable h k

example {lib f} (h : admissible lib f) :
    check (image lib f) "input" [] (expected lib f) = some (world lib f,nodes lib f) :=
  ThorFamilyReport.witnessed h

example {lib f} (h : admissible lib f) :
    ThorFamilyPacket.tree lib f = ThorFamilyGraph.obligations lib f :=
  ThorFamilyGraph.equivalent h

def fixture (lib : Bool) : File :=
  ⟨ascii (if lib then "type_of" else "main"),ascii "export",ascii "x",
    [⟨ascii "X",ascii "0",43⟩,⟨ascii "x2",ascii "9",45⟩]⟩

-- Hand-written byte offsets. Distinguish the declaration from the fn
-- keyword and the parameter from the first local, even at equal widths.
def fixed (lib : Bool) : Report :=
  let d := if lib then 13 else 0
  ⟨[("input/pilot.thor",true)],
    ⟨(0,23+d),[],[],[⟨52+d,57+d,"Binary","+","int"⟩,⟨68+d,73+d,"Binary","-","int"⟩],
      [(47+d,(0,47+d)),(56+d,(0,26+d)),(62+d,(0,62+d)),(72+d,(0,47+d)),(78+d,(0,62+d))],[]⟩ ::
      if lib then [] else [⟨(0,91),[],[],[],[],[]⟩]⟩

def inspect (lib : Bool) (f : File) : IO Unit := do
  unless admissible lib f do throw <| IO.userError "bad fixture"
  let img := image lib f
  let n := if lib then 1 else 2
  for fuel in [0,1,2,3,4,80] do
    let result := compute img "input" [] fuel
    unless result.isSome == (fuel > n) do throw <| IO.userError s!"wrong budget {fuel}"
    if let some (w,ns) := result then
      unless ns == nodes lib f && ns.length == n && w.defs == (world lib f).defs &&
          w.bodies.map (·.start) == ns.map (·.1.proc) do throw <| IO.userError "wrong graph"
  let some (_,ns,_,sig) := ThorSemanticBoundary.derive true img "input" [] 80 32 12 |
    throw <| IO.userError "missing type table"
  unless sig == ThorFamilyGraph.signatures lib f && ns == nodes lib f &&
      ThorFamilyGraph.obligations lib f && ThorFamilyPacket.tree lib f do
    throw <| IO.userError "frontend did not compose"
  let r := expected lib f
  unless accepts img "input" [] r do throw <| IO.userError "missing witness"

-- Exercise the signature reader before any report is available. These
-- are deliberately malformed catalog tokens or changed declarations,
-- outside the scalar grammar. Never infer a graph from the expected one.
def changeSignature (lib : Bool) : IO Unit := do
  let f := fixture lib
  let some (w,_) := compute (image lib f) "input" [] 80 | throw <| IO.userError "no graph"
  let d::other := w.catalog.ds | throw <| IO.userError "no declaration"
  for (i,k) in [(0,"struct"),(1,"["),(2,";"),(3,"="),(4,"?"),(5,"]"),
      (6,"+"),(7,"<"),(8,"?"),(9,"("),(d.payload.length-1,";")] do
    let some t := d.payload[i]? | throw <| IO.userError "bad token index"
    let bad := {d with payload := d.payload.set i (ThorFamilyFormals.tk k t.pos)}
    if (ThorFrontCatalog.procedure w.catalog bad).isSome then
      throw <| IO.userError s!"accepted damaged signature at {i}"
  let some arrow := d.payload[7]? | throw <| IO.userError "missing arrow"
  let gap := {d with payload := d.payload.set 7 {arrow with pos := arrow.pos+1}}
  if (ThorFrontCatalog.procedure w.catalog gap).isSome then
    throw <| IO.userError "accepted separated arrow"
  for i in [4,8] do
    let some t := d.payload[i]? | throw <| IO.userError "missing int type"
    let wrong := {d with payload := d.payload.set i (ThorFamilyFormals.tk "bool" t.pos)}
    let some changed := ThorFrontCatalog.assemble {w.catalog with ds := wrong::other} |
      throw <| IO.userError "valid bool annotation failed to parse"
    if changed.defs == w.defs || (ThorFrontBodies.analyze changed (key lib f)).isSome then
      throw <| IO.userError s!"ignored changed type at {i}"

def change (lib : Bool) : IO Unit := do
  let f := fixture lib
  let img := image lib f
  let r := fixed lib
  let some (w,ns) := compute img "input" [] 80 | throw <| IO.userError "no graph"
  let d := if lib then 13 else 0
  let fn : ThorFrontDispatch.Kind := .proc ⟨(0,23+d),[⟨"x",.atom "int" false,.required⟩],
    .atom "int" false⟩ []
  let main : ThorFrontDispatch.Kind := .proc ⟨(0,91),[],.atom "void" false⟩ []
  unless w.defs.map (·.payload) == fn :: (if lib then [] else [main]) &&
      w.bodies.map (·.fields.map Prod.fst) == [26+d] :: (if lib then [] else [[]]) &&
      expected lib f == r && compareRows ns r.rows do throw <| IO.userError "bad offsets"
  let row::tail := r.rows | throw <| IO.userError "no row"
  let [a,b] := row.facts | throw <| IO.userError "wrong fact count"
  let edge : ThorFrontDispatch.Observation := ⟨(0,56+d),some (0,23+d),[],"int"⟩
  let changed := [
    {row with proc := (0,18+d)}, {row with proc := (1,23+d)},
    {row with subst := [("T","int")]}, {row with calls := [edge]}, {row with via := [edge]},
    {row with facts := [b,a]}, {row with facts := [a]}, {row with facts := [a,b,b]},
    {row with facts := [{a with op := "-"},b]}, {row with facts := [a,{b with ty := "uint"}]},
    {row with facts := [a,{b with hi := b.hi+1}]},
    {row with links := row.links.drop 1}, {row with links := row.links ++ row.links},
    {row with links := row.links.set 1 (56+d,(0,47+d))},
    {row with links := row.links.set 3 (72+d,(0,26+d))},
    {row with links := row.links.set 4 (78+d,(0,47+d))}]
  let extra : Row := ⟨(0,91),[],[],[],[],[]⟩
  for rows in [[],tail,r.rows ++ [extra],row::row::tail] ++
      (if lib then [] else [[row],r.rows.reverse,[row,{extra with proc := (0,90)}]]) ++
      changed.map (· :: tail) do
    if accepts img "input" [] {r with rows} then throw <| IO.userError s!"accepted {repr rows}"
  let k := key lib f
  let good : ThorFrontCatalog.Output := ⟨none,.atom "int" false⟩
  for size in [ThorElabLayout.Size.mk 4 8 1,⟨8,4,1⟩,⟨8,8,2⟩] do
    if ThorFamilyResolution.layout lib f [(k,[(good,size)])] then
      throw <| IO.userError "bad scalar layout"
  let slot := (good,ThorElabLayout.Size.mk 8 8 1)
  for sig in [[],[(k,[])],[(k,[slot,slot])],[(entry f,[slot])]] do
    if ThorFamilyResolution.layout lib f sig then throw <| IO.userError "wrong result owner or arity"

#eval show IO Unit from do
  for lib in [false,true] do
    changeSignature lib
    change lib
    let base := fixture lib
    inspect lib base
    inspect lib {base with
      symbol := ascii "type_of", param := ascii "export"
      steps := [⟨ascii "set",ascii "999999999",42⟩]}
    for n in [1,3,33,81,129] do
      inspect lib {base with steps := (List.range n).map fun i =>
        ⟨ascii ("local_" ++ toString i),ascii (toString i),42 + (if i%3 == 2 then 3 else (i%3).toUInt8)⟩}
