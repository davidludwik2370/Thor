import P3FinalEntry
import P3GeneralSourceStartupFaults

/- Diagnostics describe violated source rules. A failed search for
   a reading, a parser timeout, or absence of a native response never
   supplies an error. Keep the offending tree's immediate operands. -/
namespace Production.Standard.Final.Diagnostics
open PartC (Site Callee Platform)
open General General.Spec General.Spec.Calculus General.Source Source.Sequence.Fold
open Scopes Contexts
set_option autoImplicit false

-- The first fault precedes later faults in the same file. The last
-- comparison preserves distinctions between two different explanations
-- attached to exactly the same span.
def less (x y : Cause) :=
  before x.location y.location ∨
    (x.location = y.location ∧ (x.phase < y.phase ∨
      (x.phase = y.phase ∧ (x.rule < y.rule ∨
        (x.rule = y.rule ∧ List.Lex (fun a b => before a b) x.related y.related)))))

def primary (fault : Cause → Prop) (c : Cause) :=
  fault c ∧ ∀ d, fault d → c = d ∨ less c d

def physical (p : Platform) (x : PartC.Input) (i : Origins.Prepared) (c : Cause) :=
  Files.first p x i c ∨
    ∃ fs, Files.selected p x i fs ∧ Files.conflict fs = some c

def entryError (s : Raw.Universe) (i : Origins.Prepared) : Option Cause := do
  let a := Raw.Question.answers (← Raw.Question.solve s)
  let dir := (← i.entries.head?).dir
  let u ← Reference.Surface.Opened.unique s.project.units (·.path == dir)
  guard (Raw.ready s.project a && !Entry.library i.command && !Entry.testing i.command &&
    [ThorShipPlan.Action.build,.run,.publish].contains i.command.action)
  let found := (Catalog.contents a u).contents.active.filter (·.name == "main")
  if u.name != "main" || found.isEmpty then return ⟨"check","call-site",u.identity,[]⟩
  if let m::n::_ := found then return ⟨"check","names-scope",n.site,[m.site]⟩
  none

-- Retain the whole group of diagnostics for the first failing phase,
-- including additional sites attached to the same initialization cycle.
def prior (review : Preflight) (startup : Option (Cause × List Cause))
    (entry : Option Cause) : Option (Cause × List Cause) :=
  match review with
  | .invalid c cs => some (c,cs)
  | _ => startup <|> entry.map (·,[])

-- A name clash needs two *different* declarations in the same layer.
-- A repeated key in a proposed link table is bad evidence, never bad
-- user code. Do not require a successful lookup of the disputed name.
def collision : List Names.Entry → List Names.Entry → Option Cause
  | _, [] => none
  | seen, x::xs =>
    if x.name == "_" || x.name.isEmpty then collision seen xs
    else match seen.find? (fun y => x.name == y.name && x.site != y.site) with
      | some prev => some ⟨"check","names-scope",x.site,[prev.site]⟩
      | none => collision (x::seen) xs

def duplicateIn (a : Catalog.Answers) (u : Catalog.Unit) :=
  let own := u.files.map fun f => Catalog.present a f.entries
  own.findSome? (collision []) <|>
    collision [] (own.flatten.filter (·.visibility != .fileOnly))

def duplicate (s : Raw.Universe) :=
  let a := ((Raw.Question.decisions s).map Raw.Question.answers).getD (fun _ => none)
  s.project.units.findSome? (duplicateIn a)

def preliminary (s : Raw.Universe) (i : Origins.Prepared) :=
  ((duplicate s).map (·,[])) <|>
    prior (Raw.Check.review s i) (Raw.Startup.Fault.diagnose s i) (entryError s i)

-- A partial application can fail while selecting the header or while
-- executing a selected job. In either case the callee and child ports
-- have to be real. A tied maximum does not need a winning candidate.
def callError (b : Basis) (tag : Forms.Tag Form) (i : Calculus.Input) (xs : List Child)
    (why : FailureKind) :=
  ∃ a, Written.callForm tag.syntaxData = some a ∧ resolves b.names i a ∧
    a.atUse = i.site ∧ operands i xs ∧
    (∀ x ∈ xs, staticSlots b.machine b.calls x) ∧
    ((Selection.rejects a.selection ∧ why = demandError i.here "fn-specialize") ∨
      (∃ h v gs, selectedCall b.machine b.calls i a h v gs xs ∧
        application tag.syntaxData = some a ∧
        match why with
        | .diverge => Phases.decision b.calls.phase a (b.calls.choices i.here) .diverge
        | .reject c => Phases.decision b.calls.phase a (b.calls.choices i.here) (.reject c)))

-- The parent of a broken edge still supplies the lexical environment
-- and demands. No executing continuation is inferred for the bad edge.
-- Before the fault, arities, children and group boundaries must agree
-- with the principal clauses. At the fault itself the disputed pack or
-- partition is deliberately not a premise.
inductive Broken (b : Basis) (instances : List Callee) (why : FailureKind) :
    List Nat → Calculus.Syntax → Child → Prop where
  | here {path tag f w p gs out} {children : List (Calculus.Syntax × Child)} :
      (∀ j (h : j < children.length),
        Derivation b.machine (b.sites instances) (principal b) (j::path)
          children[j].1 children[j].2) →
      Conflict b w tag p gs (children.map Prod.fst) why →
      (principal b tag.syntaxData ⟨tag.atUse,f,w,gs⟩ (children.map Prod.snd) p.raw out ∨
        callError b tag ⟨tag.atUse,f,w,gs⟩ (children.map Prod.snd) why) →
      Broken b instances why path (.node tag p gs (children.map Prod.fst))
        ⟨⟨tag.atUse,f,w,gs⟩,p,out⟩
  | outer {path tag f w p gs out} {children : List (Calculus.Syntax × Child)} {j : Nat} :
      partition b.machine.types w gs (children.map (·.2.output)) =
        some (children.map (·.2.input.want)) →
      (h : j < children.length) →
      Broken b instances why (j::path) children[j].1 children[j].2 →
      (∀ k (hk : k < children.length), k ≠ j →
        Derivation b.machine (b.sites instances) (principal b) (k::path) children[k].1 children[k].2) →
      principal b tag.syntaxData ⟨tag.atUse,f,w,gs⟩ (children.map Prod.snd) p.raw out →
      Broken b instances why path (.node tag p gs (children.map Prod.fst))
        ⟨⟨tag.atUse,f,w,gs⟩,p,out⟩

def justified (b : Basis) (ks : List Callee) (f : Lex) (w : Expected) (t : Calculus.Syntax) :=
  ∀ why, sourceFault b w t why →
    ∃ x, x.frame = f ∧ x.input.want = w ∧ Broken b ks why [] t x

structure Bound (m : Final.Project) : Prop where
  tasks : ∀ t ∈ m.program.tasks, ∀ l, prefixAt m.basis m.ops m.program t l →
    justified m.basis t.instances (staticFrame m.basis l t)
      (singleton (.value (some t.ty) true)) t.tree
  source : ∀ d ∈ m.program.source, justified m.basis (d.key :: d.enclosing)
    {head := d.header, locals := d.frame m.basis.machine :: d.captured,
     constants := m.basis.constants, tail := d.header.pureFn} (expected []) d.tree
  reported : ∀ c, c ∈ m.diagnostics ↔ FailureOf m.basis m.ops m.program m.data (.reject c)
  ordered : m.diagnostics.Pairwise less

end Production.Standard.Final.Diagnostics
