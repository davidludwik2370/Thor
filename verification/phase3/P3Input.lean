import P3Argv
import P3Physical
import P3Options

/- Independent entry selection. Filesystem replies use the platform's
   canonical names with slash separators. Bindings of entry spellings
   are relative to the request cwd. A negative listing for a resolved
   file is distinct from an unanswered query. -/
namespace Production.Origins
open PartC
open ThorShipReads (run)
open ThorFrontDiscovery (Entry)
set_option autoImplicit false

def drive (s : String) := s.toList[1]? == some ':'

def path (win : Bool) (name : String) :=
  if win then String.ofList (name.toList.map fun c => if c = '\\' then '/' else c)
  else name

def absolute (win : Bool) (cwd name : String) :=
  let k := path win name
  if k.startsWith "/" || (win && drive k) then k else key cwd k

-- Keep the separator at the filesystem root, including drive roots.
def splitPath (win : Bool) (full : String) : String × String :=
  match Argv.divide '/' full.toList.reverse with
  | none => ("",full)
  | some (leaf,dir) =>
    let prefixName := String.ofList dir.reverse
    let root := dir.isEmpty || (win && drive prefixName && dir.length == 2)
    (if root then prefixName ++ "/" else prefixName, String.ofList leaf.reverse)

-- Never silently fold an alias by collapsing separators in a key.
def components (win : Bool) (full : String) :=
  let pair := splitPath win full
  if key pair.1 pair.2 = full then pair else ("",full)

theorem rejoin (win full) :
    key (components win full).1 (components win full).2 = full := by
  simp only [components]
  split
  · assumption
  · exact literal _

def tool (p : Platform) (c : Argv.Command) :=
  match c.last "--odin" <|> p.environment.lookup "THOR_ODIN" with
  | some chosen => chosen
  | none => match p.resources (.tool "thor/odin") with
    | some (.resolved installed) => installed
    | _ => "odin"

theorem explicitTool {p : Platform} {c : Argv.Command} {name}
    (chosen : c.last "--odin" = some name) : tool p c = name := by
  simp [tool,chosen]

def builtin (p : Platform) (c : Argv.Command) (name : String) : Option String :=
  if name = "thor" then
    match p.resources (.tool "thor/runtime") with
    | some (.resolved root) => some root
    | _ => none
  else if name ∈ ["core","vendor","base"] then
    match p.resources (.tool ("odin/root/" ++ tool p c)) with
    | some (.resolved root) => some (key root name)
    | _ => none
  else none

def rootFor (p : Platform) (c : Argv.Command) (name : String) :=
  c.rootFor name <|> builtin p c name

def alternative (p : Platform) (cwd : String) (c : Argv.Command) : Option String := do
  let win := p.host.1 == "windows"
  guard (!win || !drive c.entry)
  let (name,relative) ← Argv.split ':' c.entry
  guard (!name.isEmpty && !relative.isEmpty)
  let root ← rootFor p c name
  return absolute win (absolute win cwd root) relative

def resolve (p : Platform) (cwd : String) (c : Argv.Command) : ThorShipReads.Task String :=
  let candidate := absolute (p.host.1 == "windows") cwd c.entry
  .ask (.binding candidate) fun
    | .resolved resolved => .done resolved
    | .missing =>
      match alternative p cwd c with
      | some next => .ask (.binding next) fun
        | .resolved resolved => .done resolved
        | _ => .fail
      | none => .fail
    | _ => .fail

theorem literalFirst {p : Platform} {cwd} {c : Argv.Command} {w : ThorShipReads.World} {k}
    (existsPath : w (ThorShipReads.Query.binding
      (absolute (p.host.1 == "windows") cwd c.entry)) = some (ThorShipReads.Value.resolved k)) :
    run w (resolve p cwd c) = some k := by
  simp [resolve,run,existsPath]

def select (win : Bool) (full : String) : ThorShipReads.Task Physical.Request :=
  .ask (.listing full) fun
    | .members _ => .done (.package full .entry)
    | .missing =>
      let (dir,name) := components win full
      .done (.single dir name)
    | _ => .fail

structure Prepared where
  cwd : String
  stdin : ThorInput.Bytes
  overlay : List (String × String)
  command : Argv.Command
  root : Physical.Request
  entries : List Entry

-- A virtual file can have no on-disk inode. In this case the
-- effective file reply supplies the bytes and no listing is necessary.
def pick (p : Platform) (req : Request) (c : Argv.Command) : ThorShipReads.Task Physical.Request :=
  let win := p.host.1 == "windows"
  let k := components win (absolute win req.cwd c.entry)
  if k ∈ req.overlay then .done (.single k.1 k.2)
  else ThorShipReads.bind (resolve p req.cwd c) (select win)

-- Keep the source settings independent of the translation. An Odin
-- adapter can locate generated packages, but cannot alter these flags.
def Prepared.settings (input : Prepared) (p : Platform) : Options :=
  let c := input.command
  let win := p.host.1 == "windows"
  let custom := c.collections.reverse.map fun pair => (pair.1,absolute win input.cwd pair.2)
  let lib := (builtin p c "thor").toList.map ("thor",·)
  ⟨input.cwd,tool p c,ThorShipPlan.name c.action,c.flagsForSelection,custom ++ lib⟩

theorem finalOverride (input : Prepared) (p name value before)
    (last : input.command.collections = before ++ [(name,value)]) :
    (input.settings p).collections.lookup name =
      some (absolute (p.host.1 == "windows") input.cwd value) := by
  simp [Prepared.settings,last]

def prepare (p : Platform) (req : Request) : ThorShipReads.Task Prepared :=
  match Argv.parse req.argv with
  | none => .fail
  | some c =>
    ThorShipReads.bind (pick p req c) fun root =>
    ThorShipReads.bind (Physical.files root) fun entries =>
      .done ⟨req.cwd,req.stdin,req.overlay,c,root,entries⟩

theorem prepared {p req w out} (ran : run w (prepare p req) = some out) :
    Argv.parse req.argv = some out.command ∧ req.cwd = out.cwd ∧ req.stdin = out.stdin ∧
    req.overlay = out.overlay ∧ run w (Physical.files out.root) = some out.entries ∧
    run w (pick p req out.command) = some out.root := by
  unfold prepare at ran
  split at ran
  · contradiction
  · rename_i cmd found
    simp only [ThorShipReads.chain,run,Option.bind_eq_some_iff,Option.some.injEq] at ran
    obtain ⟨root,selected,es,loaded,rfl⟩ := ran
    exact ⟨found,rfl,rfl,rfl,loaded,selected⟩

example : components true "D:/a.thor" = ("D:/","a.thor") := by decide +kernel
example : components false "/δ.thor" = ("/","δ.thor") := by decide +kernel
example : components false "/d/a:b.thor" = ("/d","a:b.thor") := by decide +kernel
example : absolute true "D:/p" "dir\\x.thor" = "D:/p/dir/x.thor" := by decide +kernel
example : absolute false "/p" "dir\\x.thor" = "/p/dir\\x.thor" := by decide +kernel

end Production.Origins
