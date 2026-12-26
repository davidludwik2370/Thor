import P3Bindings

/- Environmental assumptions for one invocation. A supported toolchain
   profile has no project path, syntax, source bytes, source classification,
   compiler output, schedule, cache contents or generated dependencies.
   A terminating source computation is a separate precondition. -/
namespace Production.Scope
open PartC (Input Platform)
open ThorShipReads (run)
open Origins (Prepared prepare request)
open Physical (effective)
set_option autoImplicit false

structure Profile where
  action : ThorShipPlan.Action
  tool : String
  options : List Argv.Field
  flags : List String
  deriving DecidableEq

def profile (p : Platform) (cmd : Argv.Command) : Profile :=
  ⟨cmd.action,Origins.tool p cmd,cmd.options,cmd.flags⟩

-- External assumption about this installation, target, build flags
-- and adequate service of finite work. The profile records flag values
-- such as SDK directories. It omits the entry operand and user arguments.
abbrev Equipment := Platform → Profile → Prop

def bytes (bs : ThorInput.Bytes) := ∀ b ∈ bs, b < 256

-- Finite source store, including overlays. Aliases may be unbounded.
-- Canonical directory keys bound the set of positive file lookups.
def Store (x : Input) :=
  bytes x.stdin ∧
  (∀ e ∈ x.overlays, bytes e.raw) ∧
  (∃ directories : List String,
    ∀ dir ns, effective x (.listing dir) = some (.members ns) → dir ∈ directories) ∧
  (∃ keys : List (String × String),
    ∀ dir file data, effective x (.file dir file) = some (.data data) →
      (dir,file) ∈ keys ∧ bytes data) ∧
  (∀ dir ns, effective x (.listing dir) = some (.members ns) →
    ∀ name ∈ ns, ∃ data, effective x (.file dir name) = some (.data data))

-- No condition on preparing imports, parsing bodies, lowering or delivery.
-- A supported request starts at a physically readable entry. Absence
-- of a transitive file can require a source diagnostic.
def Entry (env : Equipment) (p : Platform) (x : Input) (input : Prepared) :=
  run (effective x) (prepare p (request x)) = some input ∧
  Store x ∧ input.entries ≠ [] ∧ env p (profile p input.command)

def Endless (laws : Locals.Rules) (p : Platform) (x : Input) (input : Prepared) :=
  ∃ ts ps, Syntax.Project p x ts ∧ Locals.pages ts = some ps ∧
    Host.Diverges (effective x) (laws.start p input ps)

def admitted (env : Equipment) (laws : Locals.Rules) (p : Platform) (x : Input) :=
  ∃ input, Entry env p x input ∧ ¬ Endless laws p x input

-- Within a fixed installation, the language implementation has no
-- discretion about whether to cover a different project with the same
-- options. The projects can differ in content, layout, length, imports,
-- overlays and degree of nesting.
theorem another {env rules p x y src}
    (ready : admitted env rules p x)
    (input : run (effective y) (prepare p (request y)) = some src)
    (same : ∀ u, run (effective x) (prepare p (request x)) = some u →
      profile p u.command = profile p src.command)
    (files : Store y) (present : src.entries ≠ [])
    (ends : ¬ Endless rules p y src) : admitted env rules p y := by
  obtain ⟨u,⟨used,_,_,supported⟩,_⟩ := ready
  exact ⟨src,⟨input,files,present,same u used ▸ supported⟩,ends⟩

theorem sameSettings (p : Platform) (cmd : Argv.Command) (newEntry args) :
    profile p {cmd with entry := newEntry, arguments := args} = profile p cmd := rfl

-- A malformed project, unfinished interpretation, missed compiler
-- deadline, broken host call or missing answer is not itself a reason
-- to exclude work. Only a path to a genuinely infinite job qualifies.
theorem exclusion {env laws p x input} (start : Entry env p x input)
    (off : ¬ admitted env laws p x) :
    ∃ ts ps, Syntax.Project p x ts ∧ Locals.pages ts = some ps ∧
      Locals.errors ps = [] ∧ Host.Diverges (effective x) (laws.plan p input ps) := by
  have endless : Endless laws p x input := Classical.byContradiction
    (fun terminates => off ⟨input,start,terminates⟩)
  obtain ⟨ts,ps,proj,build,div⟩ := endless
  rw [Locals.Rules.start] at div
  cases h : Locals.errors ps with
  | nil =>
    rw [h] at div
    exact ⟨ts,ps,proj,build,h,div⟩
  | cons c cs => rw [h] at div; cases div

theorem mandatory {env laws p x input ts ps page w} (start : Entry env p x input)
    (proved : Syntax.Project p x ts) (built : Locals.pages ts = some ps)
    (file : page ∈ ps) (write : w ∈ Locals.writes page) (frozen : w.immutable) :
    admitted env laws p x := by
  apply Classical.byContradiction
  intro h
  obtain ⟨other,sheets,parsed,selected,ok,_⟩ := exclusion start h
  cases Syntax.unique proved parsed
  cases Option.some.inj (built.symm.trans selected)
  have hit := Locals.forbidden file write frozen
  rw [ok] at hit
  contradiction

theorem terminal {env laws p x input ts ps r} (start : Entry env p x input)
    (proved : Syntax.Project p x ts) (built : Locals.pages ts = some ps)
    (evaluated : run (effective x) (Host.analyze (laws.start p input ps)) = some r) :
    admitted env laws p x := by
  refine ⟨_,start,?_⟩
  rintro ⟨other,sheets,parsed,selected,div⟩
  cases Syntax.unique proved parsed
  cases Option.some.inj (built.symm.trans selected)
  have stop := Host.returns.mp evaluated
  rw [(Host.infinite.mpr div)] at stop
  cases stop

end Production.Scope
