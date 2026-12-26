import P3DriverProofs
import P3Requests

namespace Production.Load.Bound.Tests
open PartC Physical
open ThorShipReads (World run capture)
open ThorFrontDiscovery (Image Entry)
open ThorFrontResolve (spelling)
open RequestTests (host)
set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 45000000

def attempt : Attempt := ⟨host,[],fun _ => [],fun _ => 0⟩

-- Terminating prefixes of the actual selection machine. The witness
-- length is confined to tests and is never a language limit.
def replay (d : Driver) (a : Attempt) : Nat → Load.State → Option (Answer Snapshot)
  | 0,_ => none
  | n+1,s =>
    match Load.step d a s with
    | .next t => replay d a n t
    | .halt y => some y

theorem runs {d a n s answer} (ok : replay d a n s = some answer) :
    Runs (loader d) a s answer := by
  induction n generalizing s with
  | zero => contradiction
  | succ n ih =>
    rw [replay] at ok
    split at ok
    · rename_i next step
      exact .next step (ih ok)
    · rename_i y halt
      cases ok
      exact .halt halt

def plain := "package main\nmain :: proc() {}\n"
def migrated := "package main\t /*odin-bounds*/\nx :: 2\n"
def inactive := "#+ignore\npackage main\na :: proc(\n"
def nativeFile := "package main\ny :: 3\n"

def world : World
  | .binding "/p/." | .binding "/p" => some (.resolved "/p")
  | .listing "/p" => some (.members ["z.thor","main.thor","m.odin","n.thor"])
  | .file "/p" "main.thor" => some (.data (spelling plain))
  | .file "/p" "z.thor" => some (.data (spelling inactive))
  | .file "/p" "n.thor" => some (.data (spelling migrated))
  | .file "/p" "m.odin" => some (.data (spelling nativeFile))
  | _ => some .missing

def root (argv : List String) (overlays : List Entry := []) (w := world) : Input :=
  ⟨"/p",argv,overlays,[],w⟩

def exampleCause (rule : String) : Cause := ⟨"read",rule,("/p/main.thor",0,7),[]⟩

-- A diagnostic router for the test only. Vary the failure by the
-- pending package. A driver passing only the entry path cannot pass.
def fixture : Early := fun _ _ problem =>
  match problem with
  | .options => .done (some (exampleCause "options",[]))
  | .incomplete q =>
    match q.pending with
    | .package path _::_ => .done (some (exampleCause path,[exampleCause "import"]))
    | _ => .done none

def load (x : Input) (n := 12) :=
  replay (driver fixture) attempt n (.options x)
def bounds (x : Input) : Option (List (String × Bool)) := do
  let .done s ← load x | none
  return s.boundsPerFile
def problems (x : Input) : Option (List Cause) := do
  let .refused ds ← load x | none
  return ds.map cause

def edit (name text : String) : Entry := ⟨"/p",name,spelling text⟩

def imports := "package main\nimport \"absent\"\nmain :: proc() {}\n"
def overrideFile (text : String) := root ["build"] [edit "main.thor" text]

def mixed := [("/p/m.odin",true),("/p/main.thor",false),("/p/n.thor",true)]
def compatible := [("/p/m.odin",true),("/p/main.thor",true),("/p/n.thor",true)]

-- One selected file per active path in deterministic order. The
-- inactive broken body and unrelated overlays contribute no policy.
example : bounds (root ["build"]) = some mixed := by decide +kernel
example : bounds (root ["run"]) = some mixed := by decide +kernel
example : bounds (root ["vet"]) = some mixed := by decide +kernel
example : bounds (root ["transpile"]) = some mixed := by decide +kernel
example : bounds (root ["run","--odin-compatible"]) = some compatible := by decide +kernel
example : bounds (root ["vet","--odin-compatible"]) = some compatible := by decide +kernel
example : bounds (root ["run","--","--odin-compatible"]) = some mixed := by decide +kernel
example : bounds (root ["build","--odin","--odin-compatible"]) = some mixed := by decide +kernel
example : bounds (root ["run","--","-help"]) = some mixed := by decide +kernel
example : bounds (root ["build","-help"]) = none := by decide +kernel
example : bounds (root ["vet","--help"]) = none := by decide +kernel

example : bounds (overrideFile migrated) = some compatible := by decide +kernel
example : bounds (root ["run"] [edit "new.thor" migrated]) =
    some (mixed ++ [("/p/new.thor",true)]) := by decide +kernel
example : bounds (root ["vet"] [edit "n.thor" plain,⟨"/other","aux.thor",spelling imports⟩]) =
    some [("/p/m.odin",true),("/p/main.thor",false),("/p/n.thor",false)] := by decide +kernel
example : bounds (overrideFile "package main\n/*odin-bounds*/\nmain :: proc() {}\n") =
    some mixed := by decide +kernel
example : bounds (overrideFile "package main /*other*/ /*odin-bounds*/\nmain :: proc() {}\n") =
    some mixed := by decide +kernel

-- Conflicting selections and a failed graph edge have different
-- continuations. Neither can produce a successful snapshot.
example : problems (root ["build","-target:linux_amd64","-target:windows_amd64"]) =
    some [exampleCause "options"] := by decide +kernel
example : problems (overrideFile imports) =
    some [exampleCause "/p/absent",exampleCause "import"] := by decide +kernel

def transitive : World
  | .binding "/p/sub" => some (.resolved "/p/sub")
  | .listing "/p/sub" => some (.members ["lib.thor"])
  | .file "/p/sub" "lib.thor" => some (.data (spelling "package lib\nimport \"other\"\nx :: 2\n"))
  | q => world q

def deep := root ["build"] [edit "main.thor" "package main\nimport \"sub\"\nmain :: proc() {}\n"] transitive

theorem nested : problems deep =
    some [exampleCause "/p/sub/other",exampleCause "import"] := by decide +kernel

theorem refused :
    ∃ ds, execute (loader (driver fixture)) attempt deep = .refused ds ∧
      ds.map cause = [exampleCause "/p/sub/other",exampleCause "import"] := by
  have test := nested
  unfold problems load at test
  simp only [bind,Option.bind_eq_some_iff] at test
  obtain ⟨result,ran,e⟩ := test
  cases result with
  | refused ds => exact ⟨ds,reached (runs ran), Option.some.inj e⟩
  | _ => contradiction

end Production.Load.Bound.Tests
