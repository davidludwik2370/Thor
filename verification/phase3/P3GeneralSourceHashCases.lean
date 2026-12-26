import P3GeneralSourceHashRead
import P3GeneralSourceServiceFixture

namespace Production.Standard.General.Source.Raw.Tests.HashCases
open PartC Resolved.Core
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

def uses := "import b \"thor:basic\""
def plain := "b.hash(x)"
def fnv := "b.hash(x,algorithm=.FNV64a)"
def noAddr : Hashing.Addresses := fun _ => none
def empty : Heap := ⟨Literal.initial,1⟩
abbrev Call := Σ c : Body.Context, Hashing.Request c

def read (call : String) (ty := "string") (extra := "") (imports := uses)
    (cmd := "run") (l := Service.Library.basic) (actual := "/src/runtime/basic") :
    Option Call := do
  let dst := if call.contains "try_hash" then "value,err" else "value"
  let src := extra ++ "\nsample::proc(x:" ++ ty ++ "){" ++ dst ++ ":=" ++ call ++ "}"
  let (c,env,t) ← serviceCall src imports cmd l actual
  return ⟨c,← Hashing.request c env t⟩

def pass (code : Option Call) (x : Item) (h := empty) (addr := noAddr) : Option Hashing.Outcome := do
  let ⟨c,r⟩ ← code
  let [param] := c.head.inputs | none
  let env : Equations.Layout.Activation Item := ⟨c.head.key.1,
    [(slot (param.binder,c.head.key.2) false 0,x)],0,[]⟩
  let xs ← probeArguments r.project (Hashing.arguments r env)
  Hashing.deliver r addr h xs

def hello := [104,101,108,108,111]
def txt := Item.data (Calls.textChunk hello)
def named := "b.try_hash(seed=7,algorithm=.FNV64a,value=x)"
#guard pass (read fnv) txt == some (.done 0xa430d84680aabd0b none)
#guard pass (read plain) txt == some (.native .xxh3 hello 0)
#guard pass (read "b.hash(x,seed=91)") txt == some (.native .xxh3 hello 91)
#guard pass (read "b.hash(x,.XXH64,12)") txt == some (.native .xxh64 hello 12)
#guard pass (read named) txt == some (.done (ValueHash.digest hello 7) none)
#guard (read named).any fun a => a.2.written.map Prod.fst == ["seed","value"]
#guard pass (read "h.hash(x)" "string" "" "import h \"thor:hash\"" "build"
  .hash "/src/runtime/hash") txt == some (.native .xxh3 hello 0)
#guard pass (read "hash(x)" "string" "" "import _ \"thor:basic\" / hash" "vet") txt ==
  some (.native .xxh3 hello 0)
#guard (read plain "string" "" uses "run" .basic "/p/basic").isNone
#guard (read "b.hash(x,algorithm=.invalid)").isNone
#guard (read "b.hash(x,seed=true)").isNone
#guard (read "b.hash(x,seed=1,seed=2)").isNone

def window (bs : List Nat) := claim empty 10 0 ⟨"data",bs,[]⟩
def backing := window ([77] ++ hello ++ [99])
def view := backing.1.project 1 5 false
#guard view.any fun w =>
  pass (read fnv "[]u8") (.data (.view w)) backing.2 == some (.done 0xa430d84680aabd0b none)
#guard view.any fun w => (pass (read fnv "[]u8") (.data (.view w)) empty).isNone

def word := Hashing.word
def seq := window (word 3 ++ word 9 ++ word 50)
def payload := [10] ++ word 2 ++ [1,8,1] ++ word 3 ++ [1,8,1] ++ word 9
#guard pass (read plain "[dynamic]int") (.buffer seq.1 2) seq.2 == some (.native .xxh3 payload 0)
#guard (seq.1.project 0 16 false).any fun w =>
  pass (read plain "[]int") (.data (.view w)) seq.2 == some (.native .xxh3 payload 0)
#guard pass (read "b.try_hash(x)" "[dynamic]int") (.buffer seq.1 4) seq.2 ==
  some (.done 0 (some .invalid))
#guard (pass (read plain "[dynamic]int") (.buffer seq.1 4) seq.2).any fun x =>
  match x with
  | .panic _ .invalid => true
  | _ => false

-- Declaration order and logical content determine the stream. Seven
-- padding bytes before the int never participate.
def fields := "Pair::struct{valid:bool,n:int}"
def pair (fill : Nat) : Item :=
  .data (.record ⟨"Pair",[1] ++ List.replicate 7 fill ++ word 42,[]⟩)
def expected := [12] ++ word 2 ++ [0,1,1,8,1] ++ word 42
#guard pass (read plain "Pair" fields) (pair 0) == some (.native .xxh3 expected 0)
#guard pass (read plain "Pair" fields) (pair 255) == some (.native .xxh3 expected 0)
#guard pass (read plain "int") (.data (.number 9)) == some (.native .xxh3 ([1,8,1] ++ word 9) 0)

def showPtr : Hashing.Addresses := fun r => if r == seq.1.base then some 2048 else none
#guard pass (read plain "^int") (Sharing.pointer seq.1.base) empty showPtr ==
  some (.native .xxh3 (7 :: word 2048) 0)
#guard (pass (read plain "^int") (Sharing.pointer seq.1.base)).isNone

-- An address may occur twice in siblings. The whole string and its
-- length are emitted at both positions even though the backing is shared.
def node : Ground := .native "Node"
def describe : Objects.Description
  | .native "Node" => some (.record [.slice node])
  | .slice t => some (.slice t)
  | .native "Dual" => some (.record [.native "string",.native "string"])
  | .native "string" => some (.string 1)
  | .native "f64" => some (.plain 8 8)
  | .native "Bad" => some (.record [.map (.native "int") node])
  | _ => none
def text (r : Ref) : Value := ⟨"string",word 0 ++ word hello.length,[(0,r)]⟩
def strings := window hello
def dual : Item := .data (.record ⟨"Dual",(text strings.1.base).bits ++ (text strings.1.base).bits,
  [(0,strings.1.base),(16,strings.1.base)]⟩)
def both := [9,1] ++ word hello.length ++ hello
def isContent (x : Hashing.Read ThorInput.Bytes) (bs : ThorInput.Bytes) :=
  x.run.any fun a => a.toOption == some bs
def fails (x : Hashing.Read ThorInput.Bytes) (e : Hashing.Error) :=
  x.run.any fun a => match a with
    | .error f => f == e
    | _ => false

#guard isContent (Hashing.content describe noAddr strings.2 (.native "Dual") dual)
  ([12] ++ word 2 ++ both ++ both)
#guard fails (Hashing.content describe noAddr empty (.native "Bad") .discard) .unsupported

-- This node has a one-element slice containing itself. Its first field
-- has the same address as the node and a different type.
def self : Ref := ⟨8,1,0⟩
def image : Value := ⟨"Node",word 0 ++ word 1,[(0,self)]⟩
def cyclic := (claim empty 8 0 image).2
#guard fails (Hashing.content describe noAddr cyclic node (.data (.record image))) .cyclic
#guard (Hashing.content describe noAddr empty node (.data (.record image))).run.isNone

def flat (s : Nat) : Hashing.Read ThorInput.Bytes := do
  let rows ← Hashing.table describe (.native "f64")
  Hashing.walk empty noAddr rows 1 [] true (.native "f64") ⟨none,⟨"f64",word s,[]⟩⟩
#guard isContent (flat 0) ([2,8] ++ word 0)
#guard isContent (flat (2^63)) ([2,8] ++ word 0)
#guard isContent (flat (2^63+1)) ([2,8] ++ word (2^63+1))


def nested := "Node::struct{children:[]Node}"
#guard pass (read "b.try_hash(x)" "Node" nested) (.data (.record image)) cyclic ==
  some (.done 0 (some .cyclic))
#guard pass (read "b.try_hash(x)" "map[int]int") (.table .pairs Grow.nil) ==
  some (.done 0 (some .unsupported))
#guard pass (read "b.try_hash(x)" "set[int]") (.table .keys Grow.nil) ==
  some (.done 0 (some .unsupported))

-- At the precise schema limit the repeated type ends the traversal.
-- A different child still consumes another level.
#guard (Hashing.collect describe 2 [] node).run.any (·.isOk)
#guard (Hashing.collect describe 1 [] node).run.any fun x =>
  match x with
  | .error .deep => true
  | _ => false


end Production.Standard.General.Source.Raw.Tests.HashCases
