import ThorJoinPlan

/- Group operands before interpreting any option. Keep a lossless
   representation through command pairing. In particular, an operand
   spelling "--certificate" is data. A standalone "--" terminates
   option processing before expansion of the equals form. -/
namespace Production.Argv
set_option autoImplicit false

structure Field where
  head : String
  operand : Option String
  deriving DecidableEq, Repr

def Field.words (f : Field) := f.head :: f.operand.toList

structure Groups where
  fields : List Field := []
  tail : Option (List String) := none
  deriving DecidableEq, Repr

def Groups.words (g : Groups) := g.fields.flatMap Field.words ++
  match g.tail with
  | none => []
  | some xs => "--"::xs

def push (f : Field) (g : Groups) := {g with fields := f::g.fields}

def scan : List String → Groups
  | [] => {}
  | word::more =>
    if word = "--" then {tail := some more}
    else if word ∈ ThorJoinPlan.values then
      match more with
      | [] => push ⟨word,none⟩ {}
      | v::rest =>
        if v = "--" then push ⟨word,none⟩ {tail := some rest}
        else push ⟨word,some v⟩ (scan rest)
    else push ⟨word,none⟩ (scan more)

theorem pushed (f g) : (push f g).words = f.words ++ g.words := by
  simp [push,Groups.words,List.append_assoc]

theorem lossless : ∀ args : List String, (scan args).words = args
  | [] => rfl
  | word::more => by
    rw [scan.eq_def]
    dsimp only
    split
    · rename_i eq; subst word; rfl
    split
    · cases more with
      | nil => rfl
      | cons v rest =>
        dsimp only
        split
        · rename_i eq; subst v; rfl
        · rw [pushed,lossless rest]; rfl
    · rw [pushed,lossless more]; rfl

def certificate (f : Field) := f.head == "--certificate"

def checkArgs (args : List String) :=
  let g := scan args
  {g with fields := g.fields.filter (fun f => !certificate f)}.words

theorem noCertificate (args) (none : ∀ f ∈ (scan args).fields, f.head ≠ "--certificate") :
    checkArgs args = args := by
  have h : (scan args).fields.filter (fun f => !certificate f) = (scan args).fields := by
    apply List.filter_eq_self.mpr
    intro f mem
    simp [certificate,none f mem]
  simp only [checkArgs,h]
  exact lossless args

-- Cut just the first separator. Native flags, paths containing equals
-- signs and separated option operands are never reinterpreted.
def divide (sep : Char) : List Char → Option (List Char × List Char)
  | [] => none
  | c::cs => if c = sep then some ([],cs)
    else (divide sep cs).map fun p => (c::p.1,p.2)

theorem divided {sep chars left right} (h : divide sep chars = some (left,right)) :
    chars = left ++ sep :: right ∧ sep ∉ left := by
  induction chars generalizing left with
  | nil => contradiction
  | cons c cs ih =>
    rw [divide] at h
    split at h
    · rename_i eq; cases h; subst c; exact ⟨rfl,by simp⟩
    · rename_i ne
      obtain ⟨⟨_,_⟩,hit,eq⟩ := Option.map_eq_some_iff.mp h
      cases eq
      obtain ⟨same,first⟩ := ih hit
      exact ⟨congrArg (c :: ·) same,by simp [Ne.symm ne,first]⟩

def split (sep : Char) (s : String) :=
  (divide sep s.toList).map fun p => (String.ofList p.1,String.ofList p.2)

def expand (f : Field) : Field :=
  match f.operand with
  | some _ => f
  | none =>
    match split '=' f.head with
    | some (key,v) => if key ∈ ThorJoinPlan.values then ⟨key,some v⟩ else f
    | none => f

theorem opaqueOperand (key value) :
    expand ⟨key,some value⟩ = ⟨key,some value⟩ := rfl

def switches := ["--no-cache","--odin-compatible","-json-errors","--clear-cache",
  "--cache-report","--raw-diagnostics","--vet","--unverified","--apply","--ask",
  "--source-maps","--certificate","--record-inputs","--editor-info",
  "--native-policy-only","--no-sanitize"]

def Field.tool (f : Field) :=
  f.operand.isSome || switches.contains f.head || f.head.startsWith "--vet=" ||
    f.head.startsWith "--unverified="

def Field.positional (f : Field) := !f.head.startsWith "-"

-- A generation flag like -o:speed is legal on build, but a usage
-- error on check. Select the checked command before discarding any
-- diagnostic-only flags. The catalog partition is tested independently.
def buildOnly :=
  ["out", "o", "export-dependencies", "export-dependencies-file", "keep-temp-files",
  "build-mode", "keep-executable", "lifetime-markers", "no-crt", "no-rpath", "linker",
  "use-separate-modules", "use-single-module", "extra-linker-flags", "extra-assembler-flags",
  "microarch", "target-features", "strict-target-features", "minimum-os-version", "reloc-mode",
  "stack-protector", "disable-red-zone", "disable-unwind", "obfuscate-source-code-locations",
  "source-code-locations", "all-packages", "min-link-libs", "print-linker-flags",
  "build-diagnostics", "sanitize", "lto", "ignore-vs-search", "resource", "pdb-name",
  "subsystem", "windows-sdk-root"]
def checkOnly :=
  ["show-unused", "show-unused-with-location"]
def otherTools :=
  ["short", "in-source-order", "doc-format", "android-keystore", "android-keystore-alias",
  "android-keystore-password"]

def nativeName (f : Field) : Option String := do
  guard (!f.tool && !f.positional)
  let raw := f.head.toList.dropWhile (· == '-')
  return String.ofList (raw.takeWhile (· != ':'))

def belongs (names : List String) (f : Field) :=
  (nativeName f).any names.contains

def needsBuild (args : List String) := (scan args).fields.any (belongs buildOnly)
def verb (args : List String) := if needsBuild args then "build" else "check"

def checkedArgs (args : List String) :=
  let g := scan args
  let ignore := if needsBuild args then checkOnly ++ otherTools else otherTools
  {g with fields := g.fields.filter (fun f => !certificate f && !belongs ignore f)}.words

theorem compatible {args} (ok : ∀ f ∈ (scan args).fields,
    belongs (checkOnly ++ otherTools) f = false ∧ belongs otherTools f = false) :
    checkedArgs args = checkArgs args := by
  have same : (scan args).fields.filter (fun f => !certificate f &&
      !belongs (if needsBuild args then checkOnly ++ otherTools else otherTools) f) =
      (scan args).fields.filter (fun f => !certificate f) := by
    apply List.filter_congr
    intro f member
    obtain ⟨both,other⟩ := ok f member
    split <;> simp_all
  simp only [checkedArgs,checkArgs,same]

theorem checkedVerb (args) : verb args ≠ "transpile" := by
  unfold verb
  split <;> decide

example : verb ["--output-dir","-o:speed","a.thor"] = "check" := by decide +kernel
example : verb ["a.thor","-o:speed"] = "build" := by decide +kernel
example : checkedArgs ["a.thor","-debug","-o:speed","-show-unused","--cache-dir","-short"] =
    ["a.thor","-debug","-o:speed","--cache-dir","-short"] := by decide +kernel
example : checkedArgs ["-show-unused","a.thor","--certificate"] =
    ["-show-unused","a.thor"] := by decide +kernel

structure Command where
  action : ThorShipPlan.Action
  entry : String
  options : List Field
  flags : List String
  arguments : List String
  deriving DecidableEq, Repr

def parse : List String → Option Command
  | [] => none
  | cmd::args => do
    let act ← ThorJoinPlan.actions.find? (fun a => ThorShipPlan.name a == cmd)
    let g := scan args
    let fields := g.fields.map expand
    guard (fields.all fun f => !ThorJoinPlan.values.contains f.head || f.operand.isSome)
    let roots := fields.filter Field.positional
    guard (roots.length ≤ 1)
    let native := fields.filter (fun f => !f.positional && !f.tool)
    let tail := g.tail.getD []
    guard (tail.isEmpty || act == .run || act == .test)
    return ⟨act,(roots.head?.map Field.head).getD ".",fields.filter Field.tool,
      native.map Field.head,tail⟩

theorem action {args c} (ok : parse args = some c) :
    args.head? = some (ThorShipPlan.name c.action) := by
  cases args with
  | nil => contradiction
  | cons word rest =>
    simp only [parse,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨act,found,_,_,_,_,_,_,rfl⟩ := ok
    have same := List.find?_some found
    exact congrArg some (eq_of_beq same).symm

def Command.last (c : Command) (key : String) :=
  (c.options.reverse.find? (fun f => f.head == key)).bind Field.operand

def Command.has (c : Command) (key : String) :=
  c.options.any fun f => f.head == key

def Command.testing (c : Command) := c.action == .test || c.flags.contains "-build-mode:test"

def Command.flagsForSelection (c : Command) :=
  c.flags.filter fun flag =>
    flag != "-file" && !(flag.startsWith "-build-mode:" &&
      (c.action == .run || c.action == .test || (c.action == .publish && flag == "-build-mode:exe")))

def Command.safety (c : Command) :=
  if c.flags.contains "-no-bounds-check"
  then (c.last "--fn-safety").getD "strict" else "strict"

def Command.comptime (c : Command) := (c.last "--comptime").getD "normal"

def Command.overlays (c : Command) :=
  c.options.filterMap fun f => if f.head == "--overlay" then f.operand else none

def collection (flag : String) : Option (String × String) := do
  guard (flag.startsWith "-collection:")
  split '=' (flag.drop 12).toString

def Command.collections (c : Command) := c.flags.filterMap collection

def Command.rootFor (c : Command) (name : String) := c.collections.reverse.lookup name

theorem lastWins (c : Command) (name path) :
    ({c with flags := c.flags ++ ["-collection:" ++ name ++ "=" ++ path]}).collections =
      c.collections ++ (collection ("-collection:" ++ name ++ "=" ++ path)).toList := by
  simp only [Command.collections,List.filterMap_append]
  cases h : collection ("-collection:" ++ name ++ "=" ++ path) <;> simp [List.filterMap,h]

theorem lastBinding {c : Command} {name path before}
    (ends : c.collections = before ++ [(name,path)]) :
    c.rootFor name = some path := by
  simp [Command.rootFor,ends]

example : checkArgs ["--output-dir","--certificate","src","--certificate","--","--certificate"] =
    ["--output-dir","--certificate","src","--","--certificate"] := by decide +kernel
example : checkArgs ["--output-dir=--","--certificate","src"] =
    ["--output-dir=--","src"] := by decide +kernel
example : parse ["transpile","--cache-dir","--","src"] = none := by decide +kernel
example : parse ["check","a","b"] = none := by decide +kernel
example : parse ["run","--cache-dir=--","src","-file","--","--overlay","τ"] =
    some ⟨.run,"src",[⟨"--cache-dir",some "--"⟩],["-file"],["--overlay","τ"]⟩ := by decide +kernel
example : (parse ["check","--overlay","--overlay=first","--overlay=second=1"]).map
    Command.overlays = some ["--overlay=first","second=1"] := by decide +kernel
example : (parse ["test","--fn-safety","off"]).map Command.safety = some "strict" := by decide +kernel
example : (parse ["test","-no-bounds-check","--fn-safety=off"]).map Command.safety =
    some "off" := by decide +kernel
example : (parse ["build","-collection:k=one","-collection:k=two=a"]).bind
    (·.rootFor "k") = some "two=a" := by decide +kernel

end Production.Argv
