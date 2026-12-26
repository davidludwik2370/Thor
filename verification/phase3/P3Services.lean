import P3Standard

/- The three ordinary commands can be checked independently of standalone
   generation and editing. A duty concerns one real request on one attempt,
   never a recorded answer or an assumed successful compiler execution. -/
namespace Production.Standard
open PartC
set_option autoImplicit false

namespace Primary

def member (act : ThorShipPlan.Action) := act ∈ [.build,.run,.vet]

def outcome (t : Tools) (a : Attempt) (x : Input) (c : Argv.Command) (opt : Options) :
    Decision → Prop
  | .valid b => match c.action with
    | .build => Delivered t a x b (Build t a x b c opt.tool)
    | .run => Delivered t a x b (Run t a x b c opt.tool)
    | .vet => Delivered t a x b (fun _ => Client.Vetted b.memory c)
    | _ => False
  | .invalid first rest =>
    ∃ ds log n, Native.evaluate t.processor Revision.sources a x = .refused ds ∧
      OriginalReport x ds ∧ Client.Exit t.processor a x (.refused ds) log n ∧
      Client.Refused log n ∧ ds.map cause = first::rest

def ReadOnly (t : Tools) (a : Attempt) (x : Input) :=
  ∀ result log n, Client.Exit t.processor a x result log n → log.sourceWrites = []

def Duty (t : Tools) (a : Attempt) (x : Input) (c : Argv.Command) (opt : Options)
    (d : Decision) :=
  outcome t a x c opt d ∧ ReadOnly t a x

-- Subdivide the universal statement without changing its meaning on
-- each input. Selection can depend on the request, never on the outcome.
abbrev Selection := Platform → Input → Argv.Command → Prop

def On (book : Book) (t : Tools) (pick : Selection) :=
  ∀ a x c opt d, Schedule.Fair a.choices → book a.platform x = some (opt,d) →
    Client.Request x c c.action → member c.action → pick a.platform x c → Duty t a x c opt d

def All (book : Book) (t : Tools) := On book t (fun _ _ _ => True)

variable {book : Book} {t : Tools} {a : Attempt} {x : Input} {c : Argv.Command}
  {opt : Options} {d : Decision} {act : ThorShipPlan.Action}

theorem split (pick : Selection) :
    All book t ↔ On book t pick ∧ On book t (fun p y cmd => ¬pick p y cmd) := by
  constructor
  · intro all
    constructor <;> intro u y cmd o dec fair src req selected _ <;>
      exact all u y cmd o dec fair src req selected trivial
  · rintro ⟨left,right⟩ u y cmd o dec fair src req selected _
    by_cases yes : pick u.platform y cmd
    · exact left u y cmd o dec fair src req selected yes
    · exact right u y cmd o dec fair src req selected yes

theorem readOnlyFlag (plain : Client.ordinary c) :
    Corrections.permits x c = false := by
  have absent : Corrections.switchOn c "--apply" = false ∧
      Corrections.switchOn c "--ask" = false := by
    have each := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp plain).1
    simp only [Corrections.switchOn,List.any_eq_false]
    constructor <;> intro f h yes <;>
      obtain ⟨name,empty⟩ := (Bool.and_eq_true _ _).mp yes <;>
      have bad := each f h <;>
      simp [Client.presentation,beq_iff_eq.mp name,Option.isNone_iff_eq_none.mp empty] at bad
  simp [Corrections.permits,absent.1,absent.2]

theorem project (full : Correct book t) : All book t := by
  intro u y cmd o dec fair src req selected _
  constructor
  · cases dec with
    | valid b =>
      simp only [member,List.mem_cons,List.not_mem_nil,or_false] at selected
      rcases selected with build | run | vet
      · simp only [outcome,build]
        exact full.build _ _ _ _ _ fair src ⟨req.1,req.2.1,build⟩
      · simp only [outcome,run]
        exact full.run _ _ _ _ _ fair src ⟨req.1,req.2.1,run⟩
      · simp only [outcome,vet]
        exact full.vet _ _ _ _ _ fair src ⟨req.1,req.2.1,vet⟩
    | invalid first rest =>
      obtain ⟨ds,log,n,refused,original,exit,clean⟩ :=
        full.rejected _ _ _ _ _ _ _ fair src selected req
      rcases (full.invalid _ _ _ _ _ fair src).2 with
        ⟨_,observed,why,_⟩ | ⟨_,_,observed,_⟩ <;> rw [refused] at observed
      · cases observed
        exact ⟨ds,log,n,refused,original,exit,clean,why⟩
      · contradiction
  · intro result log n exit
    exact Classical.byContradiction fun writes =>
      Bool.noConfusion ((readOnlyFlag req.2.1 (x := y)).symm.trans
        (((full.edits _ _ _ _ _ _ _ _ fair src req.1 exit).1 writes).1))

-- Use just one invocation in a local proof. The quantifiers still
-- cover both source decisions and every returned setting.
def At (book : Book) (t : Tools) (a : Attempt) (x : Input) (c : Argv.Command) :=
  ∀ opt d, Schedule.Fair a.choices → book a.platform x = some (opt,d) →
    Client.Request x c c.action → member c.action → Duty t a x c opt d

theorem localize {pick} (h : On book t pick) (selected : pick a.platform x c) :
    At book t a x c :=
  fun _ _ f source req mode => h _ _ _ _ _ f source req mode selected

theorem atAll (h : All book t) : At book t a x c :=
  localize (pick := fun _ _ _ => True) h trivial

theorem specific (localProof : At book t a x c) (fair : Schedule.Fair a.choices)
    (source : book a.platform x = some (opt,d)) (request : Client.Request x c act)
    (tracked : member act) : Duty t a x c opt d :=
  localProof opt d fair source ⟨request.1,request.2.1,rfl⟩ (request.2.2.symm ▸ tracked)

theorem duty (all : All book t) (fair : Schedule.Fair a.choices)
    (source : book a.platform x = some (opt,d)) (request : Client.Request x c act)
    (tracked : member act) : Duty t a x c opt d :=
  specific (atAll all) fair source request tracked

variable {b : Behavior}

theorem build (ok : Duty t a x c opt (.valid b)) (request : Client.Request x c .build) :
    Delivered t a x b (Build t a x b c opt.tool) := by
  simpa only [outcome,request.2.2] using ok.1

theorem run (ok : Duty t a x c opt (.valid b)) (request : Client.Request x c .run) :
    Delivered t a x b (Run t a x b c opt.tool) := by
  simpa only [outcome,request.2.2] using ok.1

theorem vet (ok : Duty t a x c opt (.valid b)) (request : Client.Request x c .vet) :
    Delivered t a x b (fun _ => Client.Vetted b.memory c) := by
  simpa only [outcome,request.2.2] using ok.1

-- The rest of the public claim keeps generation, edit behavior, other
-- modes, full observed translation and non-vacuity requirements intact.
structure Rest (book : Book) (tools : Tools) : Prop where
  valid : ∀ a x opts b, Schedule.Fair a.choices → book a.platform x = some (opts,.valid b) →
    Output tools a x opts b
  invalid : ∀ a x opts c cs, Schedule.Fair a.choices → book a.platform x = some (opts,.invalid c cs) →
    Refusal tools a x opts c cs
  edits : ∀ a x c opts d r log n, Schedule.Fair a.choices →
    book a.platform x = some (opts,d) → Argv.parse x.argv = some c →
    Client.Exit tools.processor a x r log n → Editing.Policy book tools a x c opts d r log n
  locals : ∀ a x body, Schedule.Fair a.choices → Literal.Request tools.equipment a.platform x body →
    OrdinaryLiteral tools a x
  ordinary : Example book "quad.thor" Pilot.source
  warning : Example book "unused_block.thor" Witness.unused
  mandatory : ∃ p x opts c cs, Witness.plain "quad.thor" Pilot.forbidden x ∧
    book p x = some (opts,.invalid c cs) ∧
    ∃ opt' c' cs', book p (paired x) = some (opt',.invalid c' cs')

theorem factor : Correct book t ↔ All book t ∧ Rest book t := by
  constructor
  · intro h
    exact ⟨project h,h.valid,h.invalid,h.edits,h.locals,h.ordinary,h.warning,h.mandatory⟩
  · rintro ⟨core,rest⟩
    refine ⟨rest.valid,rest.invalid,?_,?_,?_,?_,rest.edits,rest.locals,
      rest.ordinary,rest.warning,rest.mandatory⟩
    · intro u y o v cmd fair src req
      exact build (duty core fair src req (by simp [member])) req
    · intro u y o v cmd fair src req
      exact run (duty core fair src req (by simp [member])) req
    · intro u y o v cmd fair src req
      exact vet (duty core fair src req (by simp [member])) req
    · intro u y o first rest cmd action fair src m req
      obtain ⟨ds,log,n,refused,original,exit,clean,_⟩ := (duty core fair src req m).1
      exact ⟨ds,log,n,refused,original,exit,clean⟩

end Primary
end Production.Standard
