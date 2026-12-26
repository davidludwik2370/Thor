import P3GeneralOverlap

/- Compose the selected source operations for every retained declaration,
   rather than assuming an already identical table of executable bodies.
   Lookups need no depth bound or topological ordering of the call graph. -/
namespace Production.Standard.General.Source.Package
open PartC Control
set_option autoImplicit false
variable {α : Type}

structure Activation (α : Type) where
  key : Callee
  atCall : Site
  arguments : List α
  serial : Nat

structure Definition (α : Type) where
  head : Linking.Head Ground
  source : Site → List (Linking.Input α Ground) → Nat → Node α

abbrev Declarations (α : Type) := Callee → Option (Definition α)
abbrev Dictionary (α : Type) := Activation α → Rules α

def matched (d : Definition α) (a : Activation α) :=
  (d.head.enter a.arguments a.serial).map fun xs => d.source a.atCall xs a.serial

-- Resolution separately establishes membership and unique selection.
-- Demand the actual key including substitutions, and *all* environments
-- bound by Head.enter, even if no example invoked a given specialization.
structure Covered (defs : Declarations α) (rules : Dictionary α) : Prop where
  key : ∀ k d, defs k = some d → d.head.key = k
  -- The root is the full procedure (including its return boundary),
  -- so it must supply the declared pack, even for a statement body.
  bodies : ∀ a d tree, defs a.key = some d → matched d a = some tree →
    Ready (rules a) tree d.head.signature.results

def canonical (defs : Declarations α) : Table α := fun key =>
  (defs key).map fun d =>
    Linking.Definition.activate ⟨d.head,fun site xs n => evaluate (d.source site xs n)⟩

variable {defs : Declarations α} {rules more : Dictionary α}

-- No arbitrary default for a missing extension. A coverage proof is
-- needed to extract a body from the selected operations. The original
-- argument-count fault remains common to both tables.
def byRule (ok : Covered defs rules) : Table α := fun key =>
  match h : defs key with
  | none => none
  | some d => some fun site args serial =>
    let a : Activation α := ⟨key,site,args,serial⟩
    match htree : matched d a with
    | none => .action (.stop (.failed "unmatched argument count"))
    | some tree =>
      let s := rules a
      (expected s.compatible s.odin s.thor tree).get (by
        have ready := ok.bodies a d tree h htree
        rw [composed ready.1]
        rfl)

theorem sameTable (ok : Covered defs rules) : byRule ok = canonical defs := by
  funext key
  unfold byRule canonical
  split
  · rename_i absent
    rw [absent]; rfl
  · rename_i d selected
    conv => rhs; rw [selected, Option.map_some]
    apply congrArg some
    funext site args serial
    dsimp only
    split
    · rename_i absent
      unfold matched at absent
      simp only [Option.map_eq_none_iff] at absent
      simp [Linking.Definition.activate,absent]
    · rename_i tree built
      have okTree := ok.bodies _ _ _ selected built
      obtain ⟨xs,enter,rfl⟩ := Option.map_eq_some_iff.mp built
      apply Option.some.inj
      rw [Option.some_get,composed okTree.1]
      simp [Linking.Definition.activate,enter]

def common (defs : Declarations α) (rules more : Dictionary α) :=
  ∀ a d tree, defs a.key = some d → matched d a = some tree → overlap (rules a) (more a) tree

theorem replace (ok : Covered defs rules) (agrees : common defs rules more) :
    Covered defs more := by
  refine ⟨ok.key,?_⟩
  intro a d tree selected formed
  obtain ⟨ready,types⟩ := ok.bodies _ _ _ selected formed
  exact ⟨transport (s := rules a) ready (agrees _ _ _ selected formed),types⟩

theorem missing {a : Activation α} {d tree site}
    (selected : defs a.key = some d) (built : matched d a = some tree)
    (inside : Uses site tree) (absent : lookup (rules a) site = none) :
    ¬Covered defs rules := by
  intro ok
  obtain ⟨checked,_⟩ := ok.bodies _ _ _ selected built
  obtain ⟨_,present⟩ := everySite (s := rules a) checked inside
  rw [absent] at present
  contradiction

theorem assemble (ok : Covered defs rules) {s : Rules α} {domain entries}
    (start : Prepared s domain entries) (p : Control.Project α) :
    selectAll {p with table := byRule ok} s entries =
    evaluateAll {p with table := canonical defs} entries := by
  rw [agreeAll start,sameTable ok]

-- In particular, vet observes the same attempted accesses on every
-- nondeterministic path, without a termination assumption.
theorem commands (ok : Covered defs rules) {s : Rules α} {domain entries}
    (start : Prepared s domain entries) (p : Control.Project α)
    (api : Public) (req : Context → Observation → Prop) (w : ThorShipReads.World)
    (effects : List Effect) :
    let chosen := selectAll {p with table := byRule ok} s entries
    let actual := evaluateAll {p with table := canonical defs} entries
    Flow.resolve w effects (chosen.plan api req) =
      some (.valid (Flow.behavior actual.machine api req effects)) ∧
    (Flow.behavior actual.machine api req effects).memory = Flow.memory chosen.machine := by
  dsimp only
  rw [assemble ok start]
  exact Control.Project.delivery _ _ _ _ _

end Production.Standard.General.Source.Package
