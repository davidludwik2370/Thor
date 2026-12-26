import ThorFamilyPacket

open ThorScalar ThorSharedRoute ThorFamilyPacket
set_option maxRecDepth 64000
set_option maxHeartbeats 50000000

-- Kernel checks through the full packet reader with no precomputed edits.
def named (lib : Bool) : File :=
  ⟨ascii (if lib then "table" else "main"),ascii "string",ascii "type_of",
    [⟨ascii "unreachable",ascii "0",43⟩, ⟨ascii "value2",ascii "999999999",45⟩,
     ⟨ascii "Z",ascii "2",42⟩]⟩

example (lib : Bool) : matchesFile lib (named lib) := by
  apply ThorFamily.bridge
  · cases lib <;> decide +kernel
  · cases lib <;> decide +kernel
  · apply agreement <;> cases lib <;> decide +kernel

def agreesWith (lib : Bool) (f : File) (q : ThorFamilyPlan.Plan) :=
  let s := text .thor lib f
  ThorJoinShared.withFile true ThorSharedRender.params (key lib) (input s) false
    (aligned (ThorFamilyLex.enc s) q)

#eval show IO Unit from do
  for lib in [false,true] do
    for n in [1,2,3,5,17,33,65,129] do
      let f := {named lib with steps := (List.range n).map fun i =>
        ⟨ascii ("node_" ++ toString i),ascii (toString (i+10)),([42,43,45] : List UInt8)[i%3]!⟩}
      unless admissible lib f && tree lib f do
        throw <| IO.userError s!"packet correspondence failed at {n}, mode {lib}"
    let f := named lib
    let q := ThorFamilyPlan.derived lib f
    let c := q.chain
    let a::b::rest := c.lines | throw <| IO.userError "missing lines"
    for bad in [{q with owner := q.owner + 1}, {q with splitAt := q.splitAt - 1},
      {q with start := q.start+1}, {q with param := ascii "wrong"}, {q with qual := !q.qual},
      {q with chain := {c with last := c.last - 1}},
      {q with chain := {c with lines := b::a::rest}},
      {q with chain := {c with lines := {a with op := 45}::b::rest}},
      {q with chain := {c with lines := {a with marker := a.marker-1}::b::rest}},
      {q with chain := {c with lines := b::rest}},
      {q with chain := {c with lines := a::a::b::rest}}] do
      if agreesWith lib f bad then throw <| IO.userError "incorrect typed packet"

-- Derive an original-frontend replay result for every possible observed
-- file and argument vector, discharging the instance's tree in the kernel.
example (lib : Bool) (salt w d es slot raw args)
    (freshName : ThorSharedOutput.validSalt salt) :
    let s := text .thor lib (named lib)
    ThorSharedPilot.replay lib salt s raw args = true ↔
      ∃ c final, ThorSharedRoute.build lib salt es slot (ThorSharedPilot.directory w s) d =
          some (c,final) ∧ c.2.1 = args ∧ consumeDir c final = some raw := by
  apply ThorFamilyPacket.replay_iff _ _ _ _ freshName
  · cases lib <;> decide +kernel
  · cases lib <;> decide +kernel
  · cases lib <;> decide +kernel
  · exact ⟨rfl,rfl,rfl⟩

-- A successful packet check implies the independent scalar check even
-- without any assumptions on syntax, length, output, salt or command.
example (lib salt s raw args) (accepted : ThorSharedPilot.replay lib salt s raw args) :
    ThorFamily.replay lib salt s raw args = true :=
  ((replay_factor ..).mp accepted).1
