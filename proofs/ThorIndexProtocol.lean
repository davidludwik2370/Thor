import ThorIndexExternal

/- Independent reader of the direct fragment of the parser's actual JSON
   protocol. Consume the entire reply, including non-node sections. An
   unrecognized layout is outside this check, never evidence of success. -/
namespace ThorIndexProtocol
open ThorInput ThorIndexSource ThorIndexRoute ThorIndexFrontend ThorIndexExternal
open ThorIndexBytes (Example raw)

abbrev Reader := StateT Bytes Option

def literal (s : String) : Reader Unit :=
  fun bs => (ThorIndexCache.strip (word s) bs).map ((),·)

def quoted : Reader String := do
  literal "\""
  let bytes ← get
  let s := bytes.takeWhile (fun b => b >= 32 && b < 127 && b != 34 && b != 92)
  set (bytes.drop s.length)
  literal "\""
  return textOf s

def number : Reader Nat := do
  let bytes ← get
  let ds := bytes.takeWhile digit
  guard (!ds.isEmpty && (ds.head? != some 48 || ds.length == 1))
  set (bytes.drop ds.length)
  return ds.foldl (fun n c => n*10 + (c-48)) 0

def nextIs (b : Nat) : Reader Bool := do return (← get).head? == some b

def items (parseOne : Reader α) : Nat → Reader (List α)
  | 0 => failure
  | n+1 => do
    let a ← parseOne
    if ← nextIs 44 then
      literal ","
      return a :: (← items parseOne n)
    return [a]

def array (read : Reader α) : Reader (List α) := do
  literal "["
  let xs ← if ← nextIs 93 then pure [] else items read 64
  literal "]"
  return xs

def insertKey (entry : String × α) : List (String × α) → List (String × α)
  | [] => [entry]
  | x::xs => if word entry.1 ≤ word x.1 then entry::x::xs else x :: insertKey entry xs

def attributes (read : Reader α) : Reader (List (String × α)) := do
  literal "{"
  let pair : Reader (String × α) := do
    let key ← quoted
    literal ":"
    return (key, ← read)
  let xs ← if ← nextIs 125 then pure [] else items pair 8
  literal "}"
  guard (xs.map Prod.fst).Nodup
  return xs.foldr insertKey []

def intervalBytes : Reader Span := do
  literal "["
  let lo ← number
  literal ","
  let hi ← number
  literal "]"
  guard (lo ≤ hi)
  return (lo,hi)

def optionalInterval : Reader (Option Span) := do
  if (← get).take 2 == [91,45] then
    literal "[-1,-1]"
    return none
  return some (← intervalBytes)

def flags := r###","subtype_field":false,"calling_convention":"","mutable":false,"using_field":false,"variadic":false,"by_ptr":false,"diverging":false,"partial":false,"optional_ok":false,"optional_allocator_error":false,"bounds_check":0,"type_assert_check":0,"roles":"###
def preamble := r###","private":false,"private_file":false,"target_specific":false,"test_mode":false,"excluded":false,"nodes":"###
def afterNodes := r###","edits":[],"selections":[],"comments":[],"diagnostics":[],"immutables":[],"scoped":[],"mut_parameters":[],"ro_parameters":[],"auto_parameters":[],"do_tokens":[],"optional_semicolons":[],"selection_tags":[],"file_tags":[],"features":[],"declaration_separators":"###
def ending := r###","migration_identifiers":[],"migration_file_tags":[]}"###

def absent (kind : String) (hasResult : Bool) : List String :=
  match kind with
  | "Declaration" => ["type"]
  | "Field" => ["default"]
  | "Block" => ["label"]
  | "ArrayType" => ["len"]
  | "ProcedureType" => if hasResult then [] else ["results"]
  | _ => []

def node : Reader Row := do
  literal "{\"kind\":"
  let kind ← quoted
  literal ",\"start\":"
  let a ← number
  literal ",\"end\":"
  let b ← number
  literal ",\"parent\":"
  let parent ← if ← nextIs 45 then do literal "-1"; pure none else some <$> number
  literal ",\"op\":"
  let op ← quoted
  literal ",\"name\":"
  let name ← quoted
  literal flags
  let rs ← attributes optionalInterval
  let roles := rs.filterMap fun (k,s) => s.map (k,·)
  guard ((rs.filter (·.2.isNone)).map Prod.fst ==
         absent kind ((roles.lookup "results").isSome))
  literal ",\"lists\":"
  let groups ← attributes (array intervalBytes)
  literal "}"
  return ⟨kind,(a,b),parent,name,op,0,⟨roles,groups⟩⟩

def separator : Reader (Nat × Span) := do
  literal "["
  let id ← number
  literal ","
  let a ← number
  literal ","
  let b ← number
  literal "]"
  return (id,a,b)

def response : Reader Export := do
  literal "{\"odin_root\":"
  let _ ← quoted
  literal preamble
  let ns ← array node
  literal afterNodes
  let seps ← array separator
  literal ending
  return ⟨ns,seps⟩

def read (bs : Bytes) : Option Export := do
  let (e,rest) ← response bs
  guard (rest == [] || rest == [10])
  return e

def decode (bs : Bytes) := (read bs).map merge


-- A canonical map order for the model writer. Native map permutations
-- are read separately from both real process transports in the replay.
def wrap (s : String) := "\"" ++ s ++ "\""
def bracket (xs : List String) := "[" ++ String.intercalate "," xs ++ "]"
def object (xs : List (String × String)) :=
  "{" ++ String.intercalate "," (xs.map fun (k,v) => wrap k ++ ":" ++ v) ++ "}"
def pos (s : Span) := bracket [toString s.1,toString s.2]
def emitNode (r : Row) : String :=
  let nulls := absent r.kind ((r.wire.roles.lookup "results").isSome)
  let roles := (r.wire.roles.map fun (k,s) => (k,pos s)) ++ nulls.map (·,"[-1,-1]")
  let lists := r.wire.groups.map fun (k,ss) => (k, bracket (ss.map pos))
  "{\"kind\":" ++ wrap r.kind ++ ",\"start\":" ++ toString r.span.1 ++
    ",\"end\":" ++ toString r.span.2 ++ ",\"parent\":" ++
    ((r.parent.map toString).getD "-1") ++ ",\"op\":" ++ wrap r.op ++
    ",\"name\":" ++ wrap r.name ++ flags ++ object roles ++
    ",\"lists\":" ++ object lists ++ "}"

def encode (e : Export) : Bytes :=
  word ("{\"odin_root\":\"\"" ++ preamble ++ "[") ++
    ((e.nodes.map (word ∘ emitNode)).intersperse [44]).flatten ++
    word ("]" ++ afterNodes ++ bracket (e.separators.map fun (i,a,b) =>
      bracket [toString i,toString a,toString b]) ++ ending)

def make (r : ThorIndexCache.Request) : Bytes :=
  ((frontend r.source).map encode).getD []

set_option maxRecDepth 90000
set_option maxHeartbeats 16000000

theorem roundtrip (e : Example) :
    read (((frontend (raw e)).map encode).getD []) = frontend (raw e) := by
  cases e <;> decide +kernel

theorem cold (schema context : Bytes) (e : Example) :
    decode (make ⟨schema,context,raw e⟩) = ThorIndexRows.buildRows (raw e) := by
  unfold decode make
  rw [roundtrip]
  exact same_input e

open ThorIndexProduction
def parser (cfg : Options) (store : Store) (src : Bytes) :=
  rawRead store cfg.enabled make decode ⟨word "odin-frontend-raw-v2",cfg.context,src⟩

theorem restored (cfg : Options) (store : Store) (e : Example) :
    nodes cfg (parser cfg store) (raw e) =
      some (ThorIndexArena.snapshot (ThorIndexRows.rows e)) := by
  apply unchanged cfg _ (ThorIndexArena.roundtrip e)
  rw [parser,same_stdout]
  exact (cold _ _ e).trans (ThorIndexRows.recognized e)

-- For a single delimited response, check both little-endian fields
-- before exposing the payload. A nonzero status is never a success.
def frame (status : Nat) (payload : Bytes) :=
  ThorIndexCache.le 8 payload.length ++ ThorIndexCache.le 8 status ++ payload

def unframe (input : Bytes) : Option Bytes :=
  let payload := input.drop 16
  if input.take 16 = ThorIndexCache.le 8 payload.length ++ ThorIndexCache.le 8 0
    then some payload else none

theorem transport (status : Nat) (bs : Bytes) (fits : status < 256^8) :
    unframe (frame status bs) = if status = 0 then some bs else none := by
  let header := ThorIndexCache.le 8 bs.length ++ ThorIndexCache.le 8 status
  have size : header.length = 16 := by simp [header,ThorIndexCache.width]
  have left : (header ++ bs).take 16 = header :=
    size ▸ List.take_left (l₁ := header) (l₂ := bs)
  have right : (header ++ bs).drop 16 = bs :=
    size ▸ List.drop_left (l₁ := header) (l₂ := bs)
  unfold unframe
  unfold frame
  rw [left,right]
  dsimp only [header]
  split
  · rename_i h
    have eq := ThorIndexCache.number fits (b := 0) (by decide) (List.append_cancel_left h)
    simp [eq]
  · rename_i h
    split
    · subst status; contradiction
    · rfl

end ThorIndexProtocol
