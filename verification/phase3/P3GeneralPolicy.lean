import P3GeneralStage
import P3GeneralObservations
import P3Attributes
import P3Diagnostic
import P3EditedCommands

namespace Production.Standard.General.Policy
open PartC Attributes
set_option autoImplicit false

-- Only calls into a fatal reporter, including construction of its
-- message, omit their allocation demand. The ordinary condition and
-- caller-evaluated arguments of an assertion are not report code.
inductive Action where
  | nonAllocating
  | allocate
  | target (instanceKey : Callee)
  | unresolved
  | reporting
  -- A specified conservative refusal, e.g. an allocator callback
  -- during release. Unresolved means the model lacks a decision.
  | mayAllocate
  deriving DecidableEq

structure Operation where
  location : Site
  action : Action
  deriving DecidableEq

abbrev Effects := Callee → List Operation

inductive Charge (effects : Effects) : Callee → List Site → Prop where
  | direct {k op} (hit : op ∈ effects k)
      (alloc : op.action = .allocate ∨ op.action = .mayAllocate ∨ op.action = .unresolved) : Charge effects k [op.location]
  | call {k op j rest} (hit : op ∈ effects k)
      (toCallee : op.action = .target j) (alloc : Charge effects j rest) :
      Charge effects k (op.location :: rest)

def noAllocation (effects : Effects) (k : Callee) := ∀ path, ¬Charge effects k path

theorem callee {e : Effects} {k op j} (ok : noAllocation e k) (call : op ∈ e k)
    (toCallee : op.action = .target j) : noAllocation e j :=
  fun _ charged => ok _ (.call call toCallee charged)

-- A closed set, not a maximum search depth. Handles mutual recursion.
theorem closed {e : Effects} {inv : Callee → Prop}
    (safe : ∀ k, inv k → ∀ op ∈ e k,
      match op.action with
      | .target j => inv j
      | .nonAllocating | .reporting => True
      | _ => False)
    {k} (root : inv k) : noAllocation e k := by
  intro path charge
  induction charge with
  | direct hit bad =>
    have legal := safe _ root _ hit
    rcases bad with alloc|risk|unresolved <;> simp_all
  | call hit dst _ ih =>
    have next := safe _ root _ hit
    rw [dst] at next
    exact ih next

inductive Use where
  | read | write | alias | address | typeQuery | capture | discard | attribute
  deriving DecidableEq

def qualifying : Use → Bool
  | .attribute => false
  | _ => true

structure Reference where
  binder : Site
  atUse : Site
  kind : Use
  deriving DecidableEq

def forbidden (policies : Policies) (r : Reference) : Option Cause := do
  let decl ← policies.lookup r.binder
  guard (decl.unused.isSome && qualifying r.kind)
  return ⟨"check","attr-unused",r.atUse,[r.binder]⟩

def mandatory (policies : Policies) (uses : List Reference) :=
  policies.filterMap (fun x => x.2.problem) ++ uses.filterMap (forbidden policies)

theorem enforced {p us r c} (present : r ∈ us) (issue : forbidden p r = some c) :
    c ∈ mandatory p us ∧ quiet p (.mandatory c) = false :=
  ⟨List.mem_append_right _ (List.mem_filterMap.mpr ⟨_,present,issue⟩),rfl⟩

-- Unknown facts about configuration membership never count in favor
-- of rewriting a source declaration. Recheck interdependent edits on
-- the entire revised tree. The original editing duties additionally
-- compare behavior and ensure a second apply makes no changes.
inductive Fact where
  | inactive | justified | contradicted | missing
  deriving DecidableEq

structure Change where
  declaration : Site
  rule : Rule
  deriving DecidableEq

structure Batch (Config : Type) where
  selected : Config
  relevant : Config → Prop
  changes : List Change
  policies : Policies
  support : Config → Change → Fact
  before : Config → Option Behavior
  after : Config → Option Behavior
  next : List Change

variable {Config : Type}
structure Editable (b : Batch Config) : Prop where
  includes : b.relevant b.selected
  active : ∀ c ∈ b.changes, b.support b.selected c = .justified
  allowed : ∀ c ∈ b.changes, muted b.policies c.declaration c.rule = false
  all : ∀ cfg, b.relevant cfg → ∀ c ∈ b.changes,
    b.support cfg c = .inactive ∨ b.support cfg c = .justified
  -- Compare after transporting locations to the original binders.
  preserved : ∀ cfg, b.relevant cfg → ∀ original, b.before cfg = some original →
    ∃ revised, b.after cfg = some revised ∧ General.Equivalent original revised
  stable : b.next = []

theorem uncertain {b : Batch Config} {cfg c} (needed : b.relevant cfg)
    (hit : c ∈ b.changes) (maybe : b.support cfg c = .missing) : ¬Editable b := by
  intro ok
  have complete := ok.all cfg needed c hit
  simp [maybe] at complete

-- Different errors can share a primary location. Keep the class and
-- the original declaration/use chain. No proof means no certification.
inductive Severity where
  | required | witnessed | unresolved | advice
  deriving DecidableEq

structure Alert where
  classOf : Severity
  primary : Site
  related : List Site
  reason : String
  deriving DecidableEq

def located (files : PartC.Tree) (a : Alert) :=
  inside files a.primary ∧ (∀ p ∈ a.related, inside files p) ∧ a.reason ≠ ""

def follow (pos : Site) (next : Option (Nat × List Diagnostic.Segment)) : Option Site :=
  if pos.2.1 > pos.2.2 then none else
    match next with
    | none => some pos
    | some (n,segs) =>
      if pos.2.2 > n then none
      else Diagnostic.lookup n segs pos.2.1 (pos.2.2-pos.2.1)

def remap (pos : Site) (maps : List (String → Option (Nat × List Diagnostic.Segment))) :=
  maps.foldlM (fun p m => follow p (m p.1)) pos

theorem nested (p : Site) (a b) :
    remap p (a ++ b) = (remap p a).bind (fun q => remap q b) := by
  simp [remap,List.foldlM_append]

def units (utf16 : Bool) (xs : List Char) : Nat :=
  if utf16 then xs.foldl (fun col c => col + (if c.toNat < 65536 then 1 else 2)) 0
  else (ThorFrontResolve.spelling (String.ofList xs)).length

-- No source-map bound is imported from an earlier version of an editor
-- buffer. UTF-8 byte positions must first land on a code point boundary.
def position (utf16 : Bool) (buf : ThorInput.Bytes) (offset : Nat) : Option (Nat × Nat) := do
  guard (offset ≤ buf.length)
  let text ← ThorFrontLex.decode (buf.take offset)
  let lines := text.toList.splitOn '\n'
  return (lines.length - 1,units utf16 (lines.getLast?.getD []))

end Production.Standard.General.Policy
