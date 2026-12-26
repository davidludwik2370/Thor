import P3GeneralPolicy
import P3GeneralDialect
import P3Project

/- Native behavior belongs to a source occurrence. No observation of a
   translated file, Thor process, retry, or search result is an input. -/
namespace Production.Standard.General.Source
open PartC
set_option autoImplicit false

-- Selection and content observations refer to the same file, including
-- overlays. A selected grammar packet is required only of active files.
def declarations (files : List Production.Project.File) :=
  files.filterMap fun f => f.packet.map fun p => (f.header.source,p)

theorem inactive {img e f} (ok : Production.Project.build img e = some f)
    (no : f.header.active = false) (xs) : declarations (f::xs) = declarations xs := by
  have off := (Production.Project.source ok).2.1.symm.trans no
  have absent : f.packet = none := by cases split : f.packet <;> simp_all
  simp [declarations,absent]

theorem selected {driver a x s flags t}
    (loaded : PartC.execute (Load.loader driver) a x = .done s)
    (registered : Production.Project.register s flags = some t) {e packet}
    (present : (e,packet) ∈ declarations t.files) :
    Load.observed (Physical.effective x) e ∧
      ∃ u, Frontend.select s.image e = some (some u) ∧ Frontend.packet u false = some packet ∧
        ThorFrontRoles.Ordered (ThorFrontResolve.rows packet.input) := by
  obtain ⟨file,member,found⟩ := List.mem_filterMap.mp present
  obtain ⟨v,active,eq⟩ := Option.map_eq_some_iff.mp found
  cases eq
  obtain ⟨atFile,built⟩ := Production.Project.fromDisk loaded registered file member
  have stated := Production.Project.source built
  rw [stated.1]
  rw [stated.1] at atFile
  exact ⟨atFile,stated.2.2.1 _ active⟩

theorem fixed {env p x i j} (left : Scope.Entry env p x i) (right : Scope.Entry env p x j) :
    i = j := Option.some.inj (left.1.symm.trans right.1)

-- Native premises are judgments at one constructor. Children have
-- their *own* dialects and may include arbitrary Thor terms. A native
-- rule has to accept all substitutions for those children, including
-- their effects, control transfers, locations and actual storage.
inductive Aspect where
  | lexing | declaration | lookup | overload | coercion | representation
  | operation | branch | lifetime | call | diagnostic | library
  deriving DecidableEq

inductive Rule where
  | inheritOdin (aspect : Aspect)
  | extension (id : String)
  | bounds (subject : Dialect.Subject)
  deriving DecidableEq

structure Occurrence where
  atSource : Site
  source : Dialect.Source
  rule : Rule
  -- One source span may have different native signatures, constants
  -- or callees under distinct enclosing generic substitutions.
  instances : List Callee
  -- Child indices from the resolved root, nearest edge first. Implicit
  -- operations may have identical spans, rules and substitutions.
  -- This position is independent of source locations and runtime order.
  position : List Nat
  deriving DecidableEq

def native (site : Occurrence) (compatible : Bool) : Bool :=
  match site.rule with
  | .inheritOdin _ => true
  | .extension _ => false
  | .bounds role => site.source.nativeBounds compatible ||
      [Dialect.Subject.mapKey,.enumerated,.pointer].contains role

-- The normative register supplies the vocabulary, not the meaning.
-- The definition audit compares these IDs with the register in both
-- directions. A misspelling must never invoke a catch-all interpreter.
def ruleIds : List String :=
  [
    "attr-ignore", "attr-no-alloc", "attr-unused", "basic-arena",
    "basic-clone", "basic-hash", "basic-import", "basic-map",
    "basic-pmap", "basic-reduce", "basic-sort", "basic-zip",
    "binding-immutable", "binding-slice", "call-default", "call-query",
    "call-site", "call-type", "collection-build", "collection-set",
    "contract-check", "contract-consume", "contract-drain", "contract-exclusive",
    "contract-guard", "contract-owns", "contract-read", "contract-return-owned",
    "contract-return-view", "contract-shared", "contract-take", "contract-worker",
    "contract-write", "emit-assignment", "emit-certificate", "emit-conversion",
    "emit-policy", "emit-private", "emit-readonly", "emit-resources",
    "emit-sdk", "emit-tracing", "eval-choice", "eval-defer",
    "eval-exit", "eval-order", "eval-trap", "expr-array",
    "expr-concat", "expr-constraint", "expr-extrema", "expr-interval",
    "expr-membership", "expr-power", "expr-repeat", "expr-struct",
    "expr-ternary", "fn-callback", "fn-input", "fn-named",
    "fn-result", "fn-specialize", "fn-tail", "format-fields",
    "format-helpers", "format-life", "index-sequence", "index-view",
    "loop-typed", "names-import", "names-location", "names-scope",
    "names-using", "number-big", "optional-list", "optional-panic",
    "optional-return", "phase-cache", "phase-policy", "phase-run",
    "phase-switch", "program-migration", "program-odin", "program-selection",
    "scope-owner", "storage-access", "storage-clean", "storage-generation",
    "switch-compare", "switch-result", "switch-skip", "tool-errors",
    "vet-edit", "vet-verdict"]

def admissible (site : Occurrence) : Bool :=
  match site.rule with
  | .extension id => site.source != .odin && ruleIds.contains id
  | _ => true

theorem unchanged (site : Occurrence) (file : site.source = .odin)
    (well : admissible site) (compatible) : native site compatible := by
  cases site with
  | mk pos dialect rule instances =>
    cases rule <;> simp_all [admissible,native,Dialect.Source.nativeBounds]

variable {α : Type}
structure Fragment (α : Type) where
  -- A constructor decides where expansion is legal. In particular,
  -- one expression delivering two values is not two expressions.
  signature : List (List Ground) → List Ground → Prop
  operation : List (Control.Term α) → Control.Term α

def identical (original actual : Fragment α) :=
  (∀ inputs outputs, original.signature inputs outputs ↔ actual.signature inputs outputs) ∧
    ∀ terms, original.operation terms = actual.operation terms

theorem retain (original actual : Fragment α) (ok : identical original actual)
    (p : Control.Project α) (terms h n events exit endHeap last) :
    Control.Runs p (original.operation terms) h n events exit endHeap last ↔
      Control.Runs p (actual.operation terms) h n events exit endHeap last := by rw [ok.2]

-- On the original tree enforce the selected role at *each* node.
-- The native interface may only see the selected native constructor,
-- its operand judgments and its lexical context. It is never a fallback
-- for an unimplemented Thor operation.
inductive Node (α : Type) where
  | apply (site : Occurrence) (fragment : Fragment α) (children : List (Node α))

def respects (compatible : Bool) (odin thor : Occurrence → Option (Fragment α))
    (site : Occurrence) (actual : Fragment α) : Prop :=
  admissible site ∧ ∃ expected,
    (if native site compatible then odin site else thor site) = some expected ∧
    identical expected actual

inductive Checked (compatible : Bool) (odin thor : Occurrence → Option (Fragment α)) :
    Node α → Prop where
  | node {site actual children} : respects compatible odin thor site actual →
      (∀ child ∈ children, Checked compatible odin thor child) →
      Checked compatible odin thor (.apply site actual children)

def evaluate : Node α → Control.Term α
  | .apply _ fragment children => fragment.operation (children.map evaluate)

-- Local replacement is compositional for every depth, including
-- delayed children. This result does not require a finite execution.
def expected (compatible : Bool) (odin thor : Occurrence → Option (Fragment α)) :
    Node α → Option (Control.Term α)
  | .apply site _ children =>
    if admissible site then
      (if native site compatible then odin site else thor site).bind fun fragment =>
        (children.mapM (expected compatible odin thor)).map fragment.operation
    else none

private theorem mapped {β γ : Type} (xs : List β) (op : β → Option γ) (f : β → γ)
    (all : ∀ b ∈ xs, op b = some (f b)) : xs.mapM op = some (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons,all x List.mem_cons_self,ih (fun v mem => all v (List.mem_cons_of_mem _ mem))]
    rfl

theorem composed {compatible odin thor} {tree : Node α} (ok : Checked compatible odin thor tree) :
    expected compatible odin thor tree = some (evaluate tree) := by
  induction ok with
  | @node site fragment cs selected _ ih =>
    obtain ⟨allowed,spec,hit,same⟩ := selected
    rw [expected,ite_eq_left allowed,evaluate,hit,mapped cs _ evaluate ih]
    simp [same.2]

theorem invalidRole {site : Occurrence} (no : admissible site = false)
    (compatible odin thor) (frag : Fragment α) (children) :
    expected compatible odin thor (.apply site frag children) = none ∧
    ¬Checked compatible odin thor (.apply site frag children) := by
  constructor
  · simp [expected,no]
  · rintro ⟨⟨yes,_⟩,_⟩
    rw [no] at yes
    contradiction

theorem noFallback {compatible odin thor site} {frag : Fragment α} {args}
    (own : native site compatible = false) (absent : thor site = none) :
    ¬Checked compatible odin thor (.apply site frag args) := by
  rintro ⟨⟨_,expected,found,_⟩,_⟩
  simp [own,absent] at found

end Production.Standard.General.Source
