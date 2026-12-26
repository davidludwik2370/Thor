import P3GeneralNameRules
import P3GeneralRequestKey

/- The resolved constructor fixes one local rule. Taking permissions
   from a different rule than the runtime operation is not allowed. -/
namespace Production.Standard.General.Source.Mixed
open PartC
set_option autoImplicit false

-- Exact complement of the source vocabulary. Checked against the audit.
def outside : List String :=
  ["emit-certificate","emit-conversion","emit-policy","emit-private","emit-readonly",
   "emit-resources","emit-sdk","emit-tracing","phase-cache","vet-edit","vet-verdict"]

inductive Owner where
  | inherited (aspect : Aspect)
  | extension (id : String)
  | subscript (kind : Dialect.Subject) (policy : Dialect.Rule)
  deriving DecidableEq

def route (cmd : Argv.Command) (o : Occurrence) : Option Owner :=
  match o.rule with
  | .inheritOdin a => some (.inherited a)
  | .bounds kind => some (.subscript kind (Dialect.rule o.source (cmd.has "--odin-compatible") kind))
  | .extension id =>
    if admissible o && !outside.contains id && !["index-sequence","index-view"].contains id
    then some (.extension id) else none

theorem unchanged (cmd : Argv.Command) (o : Occurrence) :
    route (Requests.project cmd) o = route cmd o := by
  have mode : (Requests.project cmd).has "--odin-compatible" = cmd.has "--odin-compatible" := by
    apply Bool.eq_iff_iff.mpr
    simp only [Argv.Command.has,Requests.project,List.any_eq_true,List.mem_filter,beq_iff_eq]
    constructor
    · rintro ⟨f,⟨mem,_⟩,head⟩
      exact ⟨f,mem,head⟩
    · rintro ⟨⟨head,operand⟩,mem,rfl⟩
      refine ⟨_,⟨mem,?_⟩,rfl⟩
      cases operand <;> simp [Requests.report,Client.presentation]
  simp only [route,mode]

def delegated : Owner → Bool
  | .inherited _ | .subscript _ .native | .subscript _ .inherited => true
  | .extension _ | .subscript _ .relative => false

theorem aligned {cmd o k} (hit : route cmd o = some k) :
    native o (cmd.has "--odin-compatible") = delegated k := by
  unfold route at hit
  cases h : o.rule with
  | inheritOdin a => simp [h] at hit; subst k; simp [native,h,delegated]
  | extension id =>
    simp only [h] at hit
    split at hit <;> cases hit
    simp [native,h,delegated]
  | bounds kind =>
    simp [h] at hit
    subst k
    cases kind <;> cases e : o.source.nativeBounds (cmd.has "--odin-compatible") <;>
      simp [native,h,Dialect.rule,e,delegated]

-- One instance of the constructor's rule for this resolved site.
-- Retain the operand partition, demanded conversions and both place bits.
structure Local (α : Type) where
  inputs : List Wiring.Pack
  output : Wiring.Pack
  fragment : Fragment α

-- The original span is for diagnostics and scope. It is not a node
-- identifier. In particular two implicit projections of a single pack
-- can have the same span, substitution and kind. Derive their positions
-- from the actual child order, including children not taken at runtime.
def position : Wiring.Form → List Nat
  | .atUse o _ _ _ => o.position

def branches : Wiring.Form → Bool
  | .atUse o _ _ children =>
    (children.map position == (List.range children.length).map (fun i => i :: o.position)) &&
    (children.map branches).all id

def positioned (root : Wiring.Form) : Bool :=
  (position root).isEmpty && branches root

theorem child {o ins out children} (ok : branches (.atUse o ins out children) = true)
    (i : Nat) (inside : i < children.length) :
    position children[i] = i :: o.position ∧ branches children[i] = true := by
  rw [branches,Bool.and_eq_true,beq_iff_eq] at ok
  have eq := congrArg (fun xs => xs[i]?) ok.1
  constructor
  · simpa [List.getElem?_map,List.getElem?_eq_getElem,inside] using eq
  · exact List.all_eq_true.mp ok.2 _ (List.mem_map_of_mem (List.getElem_mem inside))

theorem siblings {o ins out children} (ok : branches (.atUse o ins out children) = true)
    {i j : Nat} (left : i < children.length) (right : j < children.length)
    (different : i ≠ j) : position children[i] ≠ position children[j] := by
  rw [(child ok i left).1,(child ok j right).1]
  exact fun eq => different (List.cons.inj eq).1

-- Reading the path back from the root recovers the actual source
-- occurrence, independent of how its fragment evaluates.
def locate (root : Wiring.Form) : List Nat → Option Wiring.Form
  | [] => some root
  | i :: path => do
    let .atUse _ _ _ children ← locate root path
    children[i]?

def original : Wiring.Form → Occurrence
  | .atUse o _ _ _ => o

private theorem recover {α : Type} {rules : Rules α} {root tree form} {o : Occurrence}
    (ok : Wiring.Connects rules form tree) (valid : branches form = true)
    (atRoot : locate root (position form) = some form) (path : Uses o tree) :
    (locate root o.position).map original = some o := by
  induction ok with
  | @node site f ins outs edges _ _ _ _ ih =>
    cases path with
    | here =>
      rw [show locate root o.position = _ from atRoot]
      rfl
    | child mem sub =>
      obtain ⟨e,inList,rfl⟩ := List.mem_map.mp mem
      obtain ⟨i,bounded,rfl⟩ := List.getElem_of_mem inList
      have pieces := child valid i (by simp [bounded])
      simp only [List.getElem_map] at pieces
      apply ih _ (List.getElem_mem bounded) pieces.2 _ sub
      rw [pieces.1,locate,show locate root site.position = _ from atRoot]
      simp [bounded]

theorem resolvePath {α : Type} {rules : Rules α} {tree form} {o : Occurrence}
    (ok : Wiring.Connects rules form tree) (valid : positioned form = true)
    (path : Uses o tree) : (locate form o.position).map original = some o := by
  rw [positioned,Bool.and_eq_true,List.isEmpty_iff] at valid
  exact recover ok valid.2 (by rw [valid.1,locate]) path

theorem uniquePosition {α : Type} {rules : Rules α} {tree form} {o u : Occurrence}
    (ok : Wiring.Connects rules form tree) (valid : positioned form = true)
    (p : Uses o tree) (q : Uses u tree) (same : o.position = u.position) : o = u := by
  have hit := resolvePath ok valid p
  rw [same,resolvePath ok valid q] at hit
  exact (Option.some.inj hit).symm

-- Parameterized only by local semantics at the resolved boundary.
-- The caller supplies the fixed inherited operation or the named
-- definition, never a replacement selected by success of an execution.
abbrev Basis (α : Type) := Owner → Occurrence → Option (Local α)

variable {α : Type}
def atUse (c : Argv.Command) (b : Basis α) (o : Occurrence) :=
  (route c o).bind fun k => b k o

def operands (c : Argv.Command) (b : Basis α) : NameRules.Clause α :=
  fun o ins outs f => ∃ d, atUse c b o = some d ∧ ins = d.inputs ∧ outs = d.output ∧
    identical d.fragment f

def dictionary (active : List Frontend.Unit) (c : Argv.Command) (b : Basis α) : Rules α :=
  let pick := fun side o => if (route c o).map delegated = some side
    then (atUse c b o).map Local.fragment else none
  FileRules.restrict active ⟨c.has "--odin-compatible",pick true,pick false⟩

def Formed (active : List Frontend.Unit) (c : Argv.Command) (b : Basis α)
    (form : Wiring.Form) (tree : Node α) :=
  positioned form = true ∧ NameRules.CheckedForm (dictionary active c b) (operands c b) form tree

variable {files : List Frontend.Unit} {cmd : Argv.Command} {basis : Basis α}
  {form : Wiring.Form} {tree : Node α} {o : Occurrence}

theorem each (ok : Formed files cmd basis form tree) (path : Uses o tree) :
    FileRules.atSite files o.atSource = some o.source ∧
    ∃ k d, route cmd o = some k ∧ native o (cmd.has "--odin-compatible") = delegated k ∧
      basis k o = some d := by
  have ready := NameRules.connects ok.2
  have fromFile := FileRules.anchored ready path
  obtain ⟨f,picked⟩ := everySite (s := dictionary files cmd basis) (Wiring.ready ready).1 path
  cases h : route cmd o with
  | none => simp [lookup,dictionary,FileRules.restrict,fromFile,h] at picked
  | some k =>
    have side := aligned h
    have found : (basis k o).map Local.fragment = some f := by
      cases e : delegated k <;>
        simpa [lookup,dictionary,FileRules.restrict,fromFile,side,e,h,atUse] using picked
    obtain ⟨d,hit,_⟩ := Option.map_eq_some_iff.mp found
    exact ⟨fromFile,k,d,rfl,side,hit⟩

theorem exactPacks {ins outs fs f es}
    (ok : Formed files cmd basis (.atUse o ins outs fs) (.apply o f es)) :
    ∃ d, atUse cmd basis o = some d ∧ ins = d.inputs ∧ outs = d.output ∧
      identical d.fragment f := NameRules.prescribed ok.2

theorem unique {other : Node α} (x : Formed files cmd basis form tree)
    (y : Formed files cmd basis form other) : evaluate tree = evaluate other :=
  Option.some.inj ((Wiring.behavior (NameRules.connects x.2)).symm.trans
    (Wiring.behavior (NameRules.connects y.2)))

theorem commands {defs : Package.Declarations α} {bases : Package.Activation α → Basis α}
    {forms : Callee → Option Wiring.Form}
    (keep : ∀ k, (defs k).isSome = (forms k).isSome)
    (head : ∀ k d t, defs k = some d → forms k = some t →
        d.head.key = k ∧ Wiring.output t = d.head.signature.results.map (fun u => (u,Wiring.Role.value)))
    (all : ∀ a d t n, defs a.key = some d → forms a.key = some t →
        Package.matched d a = some n → Formed files cmd (bases a) t n) :
    Package.Covered defs (fun a => dictionary files cmd (bases a)) :=
  NameRules.commands (laws := fun a => operands cmd (bases a)) keep head
    (fun a d t n found input use => (all a d t n found input use).2)

end Production.Standard.General.Source.Mixed
