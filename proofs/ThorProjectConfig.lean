import Std

/- The file front end has classified OS and architecture suffixes and
   parsed the tags. Unknown names are not silently made into disjuncts. -/
namespace ThorProjectConfig

inductive Value where
  | flag (b : Bool)
  | number (i : Int)
  | text (s : String)
  deriving DecidableEq

structure Config where
  os : String
  arch : String
  project : String
  testing : Bool := false
  defines : List (String × Value) := []
  deriving DecidableEq

structure Axis where
  allow : List String := []
  deny : List String := []
  deriving DecidableEq

structure Group where
  os : Axis := {}
  arch : Axis := {}
  deriving DecidableEq

-- A project group uses conjunction even for positive words.
abbrev Names := List (Bool × String)
inductive Suffix where
  | other | os (s : String) | arch (a : String)
  deriving DecidableEq

structure Header where
  directoryMode : Bool := true
  hidden : Bool := false
  last : Suffix := .other
  prev : Suffix := .other
  ignored : Bool := false
  testOnly : Bool := false
  lines : List (List Group) := []
  projects : List Names := []
  deriving DecidableEq

def Accept (a : Axis) (s : String) :=
  (a.allow = [] ∨ s ∈ a.allow) ∧ s ∉ a.deny

def NameMatch (s : String) (g : Names) :=
  ∀ p ∈ g, (p.1 = true ↔ s = p.2)

def SuffixMatch (c : Config) (h : Header) : Prop :=
  let hits := fun t => match t with
    | Suffix.os s => c.os = s
    | .arch a => c.arch = a
    | .other => True
  hits h.last ∧ match h.last,h.prev with
    | .os _,.arch _ | .arch _,.os _ => hits h.prev
    | _,_ => True

def Enabled (c : Config) (h : Header) :=
  (h.directoryMode = false ∨ (h.hidden = false ∧ SuffixMatch c h)) ∧
  h.ignored = false ∧ (h.testOnly = false ∨ c.testing = true) ∧
  (∀ l ∈ h.lines, ∃ g ∈ l, Accept g.os c.os ∧ Accept g.arch c.arch) ∧
  (c.project = "" ∨ h.projects = [] ∨ ∃ ps ∈ h.projects, NameMatch c.project ps)

def allows (s : String) (a : Axis) :=
  (a.allow.isEmpty || a.allow.contains s) && !a.deny.contains s

def filename (c : Config) (x y : Suffix) := match x,y with
  | .arch a,.os s | .os s,.arch a => c.os == s && c.arch == a
  | .arch a,_ => c.arch == a
  | .os s,_ => c.os == s
  | _,_ => true

def select (c : Config) (h : Header) :=
  (!h.directoryMode || (!h.hidden && filename c h.last h.prev)) &&
  !h.ignored && (!h.testOnly || c.testing) &&
  h.lines.all (fun l => l.any fun g => allows c.os g.os && allows c.arch g.arch) &&
  (c.project == "" || h.projects.isEmpty ||
    h.projects.any fun ps => ps.all fun p => p.1 == (c.project == p.2))

theorem suffix (c h) : filename c h.last h.prev ↔ SuffixMatch c h := by
  unfold SuffixMatch
  cases h.last <;> cases h.prev <;> simp [filename,and_comm]

theorem axis (s a) : allows s a ↔ Accept a s := by
  simp [allows,Accept]

theorem selection (c h) : select c h ↔ Enabled c h := by
  simp [select,Enabled,suffix,axis,NameMatch,and_assoc,or_assoc]

end ThorProjectConfig
