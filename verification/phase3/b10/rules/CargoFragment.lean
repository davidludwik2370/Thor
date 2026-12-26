import Std

/- An independent fragment. No production program, expected compiler answer,
   toolchain import, platform, or reviewer-provided typing witness. -/
namespace Independent.Cargo
set_option autoImplicit false

abbrev Bytes := List Nat
abbrev Files := List (String × Bytes)
def ascii (s : String) : Bytes := s.toList.map Char.toNat

def read (fs : Files) (path : String) : Option Bytes := do
  let [(_,bs)] := fs.filter (·.1 == path) | none
  guard (!path.isEmpty && bs.all (· < 256))
  return bs

def component (s : String) : Bool :=
  !s.isEmpty && s != "." && s != ".." &&
  s.toList.all fun c => c.isAlphanum || ['_', '-', '.'].contains c

-- Character lists keep the closed examples reducible inside the kernel.
def relative (s : String) : Bool :=
  (s.toList.splitOn '/').all (fun cs => component (String.ofList cs))

def rustFile (s : String) : Bool := s.toList.reverse.take 3 == ['s','r','.']

def quoted (bs : Bytes) : List String :=
  ((bs.map Char.ofNat).splitOn '"').map String.ofList

def join (dir : List String) (leaf : String) : String :=
  String.intercalate "/" (dir ++ [leaf])

structure Target where
  root : String
  edition : String
  deriving BEq, DecidableEq, Repr

-- One canonical, explicit [[bin]], no dependency or implicit target selection.
-- Inputs outside this grammar carry no judgment about general TOML or Cargo.
def manifest (name edition path : String) : Bytes :=
  ascii ("[package]\nname = \"" ++ name ++ "\"\nversion = \"0.1.0\"\nedition = \"" ++
    edition ++ "\"\nautobins = false\n\n[[bin]]\nname = \"" ++ name ++ "\"\npath = \"" ++ path ++ "\"\n")

-- Conservative ASCII subset of package identifiers, excluding Cargo's
-- output directories. No case-folding or device-name rules are inferred.
def nameOK (bin : String) : Bool :=
  match bin.toList with
  | [] => false
  | head :: tail => (head.isAlpha || head == '_') &&
      tail.all (fun c => c.isAlphanum || c == '_' || c == '-') &&
      !["build","deps","examples","incremental"].contains bin

def decode (bin : String) (bs : Bytes) : Option Target := do
  guard (bs.all (· < 128))
  let [_,_,_,_,_,ed,_,_,_,path,_] := quoted bs | none
  guard (nameOK bin)
  guard (["2018","2021","2024"].contains ed && relative path)
  guard (bs == manifest bin ed path)
  return ⟨path,ed⟩

def select (fs : Files) (dir : List String) (bin : String) : Option Target := do
  guard (dir.all component)
  let t ← decode bin (← read fs (join dir "Cargo.toml"))
  return ⟨join dir t.root,t.edition⟩

theorem relativeRoot (fs : Files) (dir : List String) (bin : String) (bs : Bytes)
    (t : Target) (clean : dir.all component)
    (found : read fs (join dir "Cargo.toml") = some bs)
    (parsed : decode bin bs = some t) :
    select fs dir bin = some ⟨join dir t.root,t.edition⟩ := by
  simp [select,clean,found,parsed,guard]

-- Recognize whole lexical tokens. No collapsing "fnmain" or "ma in".
def space (b : Nat) : Bool := [9,10,13,32].contains b

def tokens : Bytes → List Bytes
  | [] => []
  | b :: bs =>
    let rest := tokens bs
    if space b then rest
    else if [40,41,123,125,59].contains b then [b] :: rest
    else match bs,rest with
      | c :: _,word :: tail =>
        if space c || [40,41,123,125,59].contains c then [b] :: rest
        else (b :: word) :: tail
      | _,_ => [b] :: rest

inductive Verdict where
  | returnsUnit | invalid
  deriving BEq, DecidableEq, Repr

-- main with omitted result type expects (). A bool tail fails that check.
-- Distinguish a definite error in the grammar from no rule for a program.
def classify (bs : Bytes) : Option Verdict := do
  guard (bs.all (· < 128))
  let ts := tokens bs
  if ts == ["fn","main","(",")","{","}"].map ascii ||
     ts == ["fn","main","(",")","{","return",";","}"].map ascii then return .returnsUnit
  if ts == ["fn","main","(","{","}"].map ascii ||
     ts == ["fn","main","(",")","{","true","}"].map ascii ||
     ts == ["fn","main","(",")","{","false","}"].map ascii then return .invalid
  none

def check (fs : Files) (dir : List String) (bin : String) : Option Verdict := do
  let t ← select fs dir bin
  classify (← read fs t.root)

theorem checkSelected (fs : Files) (dir : List String) (bin : String) (bs code : Bytes)
    (t : Target) (clean : dir.all component)
    (found : read fs (join dir "Cargo.toml") = some bs)
    (parsed : decode bin bs = some t)
    (entry : read fs (join dir t.root) = some code) :
    check fs dir bin = classify code := by
  simp [check,relativeRoot fs dir bin bs t clean found parsed,entry]

end Independent.Cargo
