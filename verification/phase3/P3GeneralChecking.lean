import P3GeneralCommandLink
import P3GeneralPolicy
import P3Ordinary

namespace Production.Standard.General.Source.Checks
open PartC
set_option autoImplicit false

-- One checking pass. The enclosing rule knows which judgments require
-- a previous result. Byte offsets alone cannot decide that relation.
def peers : Preflight → Preflight → Preflight
  | .incomplete,_ | _,.incomplete => .incomplete
  | .ready,b => b
  | a,.ready => a
  | .invalid x xs,.invalid y ys => .invalid x (xs ++ y::ys)

def requires (prior : Preflight) (later : Unit → Preflight) :=
  match prior with
  | .ready => later ()
  | other => other

-- Use for compile-time exclusion, never for an ordinary runtime branch.
def retained (active : Bool) (check : Unit → Preflight) : Preflight :=
  if active then check () else .ready

-- A policy pass stops at its first invalid declaration or forbidden
-- use. Its references are in source traversal order after resolution.
def declarations (ps : Attributes.Policies) (refs : List Policy.Reference) : Preflight :=
  match Policy.mandatory ps refs with
  | [] => .ready
  | c::_ => .invalid c []

theorem checked {ps refs} :
    declarations ps refs = .ready ↔ Policy.mandatory ps refs = [] := by
  unfold declarations
  cases Policy.mandatory ps refs <;> simp

theorem firstUse {ps refs r c} (hit : r ∈ refs) (bad : Policy.forbidden ps r = some c) :
    ∃ first, declarations ps refs = .invalid first [] ∧
      first ∈ Policy.mandatory ps refs ∧ Attributes.quiet ps (.mandatory first) = false := by
  have present := (Policy.enforced hit bad).1
  unfold declarations
  cases found : Policy.mandatory ps refs with
  | nil => simp [found] at present
  | cons x xs => exact ⟨x,rfl,List.mem_cons_self,rfl⟩

theorem regroup (a b c) : peers (peers a b) c = peers a (peers b c) := by
  cases a <;> cases b <;> cases c <;> simp [peers]

theorem clean {a b} : peers a b = .ready ↔ a = .ready ∧ b = .ready := by
  cases a <;> cases b <;> simp [peers]

theorem sequential (a b c) :
    requires (requires a b) c = requires a (fun _ => requires (b ()) c) := by
  cases a <;> rfl

-- The continuation may still lack a source reading. A known failure
-- never forces it. All commands see the same selected jobs and roots.
variable {α : Type}
def request (cfg : Sequence.Config) (check : Preflight)
    (next : Unit → Option (Sequence.Steps α)) : Option Flow.Plan :=
  prepare check fun _ => (next ()).map (Sequence.plan cfg)

theorem refused (cfg first rest) (next : Unit → Option (Sequence.Steps α)) (w) :
    assess w (request cfg (.invalid first rest) next) = .decided (.invalid first rest) :=
  rejectEarly _ _ _ _

theorem completed {cfg check w d} {next : Unit → Option (Sequence.Steps α)} :
    assess w (request cfg check next) = .decided d ↔
      check = .ready ∧ (∃ s, next () = some s ∧
        Sequence.decision (Sequence.finish cfg s []) = some d) ∨
      ∃ why others, check = .invalid why others ∧ d = .invalid why others := by
  cases check with
  | incomplete => simp [request,prepare,assess]
  | invalid why others =>
    simp [refused]
    constructor
    · intro h
      exact ⟨why,others,⟨rfl,rfl⟩,h.symm⟩
    · rintro ⟨_,_,⟨rfl,rfl⟩,e⟩
      exact e.symm
  | ready =>
    cases h : next () with
    | none => simp [request,prepare,h,assess]
    | some s => simp [request,prepare,h,decided,Sequence.agrees]

theorem sourceError {cfg check w first rest} {next : Unit → Option (Sequence.Steps α)}
    (failure : assess w (request cfg check next) = .decided (.invalid first rest)) :
    check = .invalid first rest ∨
    (check = .ready ∧ ∃ s, next () = some s ∧
      Sequence.finish cfg s [] = .error first rest) := by
  rcases completed.mp failure with ⟨rfl,s,found,got⟩|⟨why,others,eq,matchCause⟩
  · right
    refine ⟨rfl,s,found,?_⟩
    cases h : Sequence.finish cfg s [] <;> simp [h,Sequence.decision] at got
    exact got.1 ▸ got.2 ▸ rfl
  · cases matchCause
    exact .inl eq

theorem vetted {cfg check w b} {next : Unit → Option (Sequence.Steps α)}
    (ok : assess w (request cfg check next) = .decided (.valid b))
    (report : Native.Report) (code : Int) :
    check = .ready ∧ ∃ s rt log, next () = some s ∧ Sequence.finish cfg s [] = .ready rt log ∧
      (Vetting.Sound b.memory report code ↔
       Vetting.Sound (Flow.memory (Sequence.selected rt).machine) report code) := by
  rcases completed.mp ok with ⟨ready,s,found,answer⟩|⟨_,_,_,e⟩
  · obtain ⟨rt,log,done,same⟩ := Sequence.verdict
      ((Sequence.agrees cfg s w []).trans answer) report code
    exact ⟨ready,s,rt,log,found,done,same⟩
  · contradiction

-- Project each span independently. In particular a host failure can
-- include a note in a different file from the original request.
def project (maps : List (String → Option (Nat × List Diagnostic.Segment)))
    (n : Notice) : Option Notice := do
  let primary ← Policy.remap n.primary maps
  let related ← n.related.mapM fun p => Policy.remap p maps
  return { n with primary, related }

theorem projected {maps n result} :
    project maps n = some result ↔
      Policy.remap n.primary maps = some result.primary ∧
      n.related.mapM (fun p => Policy.remap p maps) = some result.related ∧
      n.phase = result.phase ∧ n.rule = result.rule ∧ n.message = result.message := by
  cases n
  cases result
  simp [project,Option.bind_eq_some_iff]
  <;> grind

-- Source checking fixes the required locations before any renderer
-- runs. A delivered refusal must account for each of them.
theorem accounted {cfg check w first rest} {next : Unit → Option (Sequence.Steps α)}
    {t a x c opt root}
    (failure : assess w (request cfg check next) = .decided (.invalid first rest))
    (met : Primary.Duty t a x c opt (.invalid first rest)) (member : root ∈ first::rest) :
    (check = .invalid first rest ∨
      (check = .ready ∧ ∃ s, next () = some s ∧ Sequence.finish cfg s [] = .error first rest)) ∧
    Origins.Original x root.location ∧ ∀ p ∈ root.related, Origins.Original x p := by
  obtain ⟨_,_,ns,_,_,original,same⟩ := Reviewed.denied met
  refine ⟨sourceError failure,?_⟩
  rw [← same] at member
  obtain ⟨n,mem,rfl⟩ := List.mem_map.mp member
  exact (original n mem).2

end Production.Standard.General.Source.Checks
