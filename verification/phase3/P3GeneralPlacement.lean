import P3GeneralContinuation

namespace Production.Standard.General.Source.Sequence.Fold.Placement
open PartC Application Application.Callable Staging
set_option autoImplicit false

-- A path is read from the outside in on the resolved source tree.
-- An ordinary strict child inherits its context. Decisions use static
-- truth, never a sample of a later runtime execution.
inductive Sink where
  | runtime | constant | input
  deriving DecidableEq
inductive Form where
  | ordinary | forced | statement
  deriving DecidableEq
structure Position where
  reach : Truth := .yes
  barrier : Bool := false
  sink : Sink := .runtime
  deriving DecidableEq

inductive Edge where
  | unevaluated                     -- type query or discarded syntax
  | marker                          -- operand of #runtime
  | binding (constant : Bool)       -- constant context vs := or :>
  | argument (explicitRun : Bool)   -- argument of the enclosing call
  | branch (guard : Truth) (takeYes : Bool)

-- The same edge applies to a lazy right operand, a branch body or
-- the body and post of a loop. An expression proving the guard still
-- has its own position before that edge.
def enter (p : Position) : Edge → Position
  | .unevaluated => {p with reach := .no}
  | .marker => {p with barrier := true}
  | .binding k => {p with sink := if k then .constant else .runtime}
  | .argument explicitRun =>
    {p with sink := if explicitRun || p.sink != .runtime then .input else .runtime}
  | .branch t b =>
    let alternatives := Staging.branches (p.reach != .no) t
    let possible := if b then alternatives.1 else alternatives.2
    {p with reach := if !possible then .no else if t == .maybe then .maybe else p.reach}

def descend (p : Position) (path : List Edge) := path.foldl enter p

-- The next label and the default are evaluated only after all earlier
-- labels miss. A case body additionally requires its own match.
def arm (prior : List Truth) (here : Option Truth) :=
  prior.map (fun t => Edge.branch t false) ++
    here.toList.map (fun t => Edge.branch t true)

def demand (p : Position) : Form → Fold.Demand
  | .statement => .statement
  | .forced => if p.sink == .input then .operand true else .forced (p.sink == .constant)
  | .ordinary => if p.sink == .input then .operand false else .automatic (p.sink == .constant)

def useAt (p : Position) (f : Form) (target : String × String) : Use :=
  ⟨demand p f,p.barrier,target⟩

-- Both names are in the pinned Odin target vocabulary. The table is
-- supplied by the same installation as source selection. No fallback
-- to a native host on an unknown or conflicting target.
abbrev Machine := String × String
-- Odin accepts one or two dashes and either value separator. Option
-- names are case sensitive. Target *values* match the installation's
-- named_targets without regard to ASCII case. A missing value must not
-- make the request look like a request without a target.
def targetName (raw : String) : Option String :=
  let payload := match raw.toList with
    | '-'::'-'::rest | '-'::rest => rest
    | _ => []
  match payload with
  | ['t','a','r','g','e','t'] => some ""
  | 't'::'a'::'r'::'g'::'e'::'t'::sep::value =>
    if sep == ':' || sep == '=' then some (String.ofList (value.map Char.toLower))
    else none
  | _ => none

def destination (decode : String → Option Machine) (host : Machine) (cmd : Argv.Command) :=
  match cmd.flags.filterMap targetName with
  | [] => some host
  | [key] => if key == "" then none else decode key
  | _ => none

def place (p : Position) (f : Form) (target : Machine) (r : Request) : Request :=
  {r with demand := useAt p f target}

variable {α : Type}
noncomputable def compile (decode : String → Option Machine) (cmd : Argv.Command)
    (c : Context) (path : List Edge) (form : Form) (r : Request) (s : Storage)
    (off keep : Steps α) (next : List Value → Shared → Steps α) : Option (Steps α) :=
  let p := descend {} path
  if p.reach == .no then some off else
  match destination decode c.host cmd with
  | none => none
  | some target =>
    let q := place p form target r
    if p.reach == .maybe && q.demand.need == .optional then some keep else
    Static.compile (site c (profile cmd) q s) true off keep (resume next)

theorem compose (p : Position) (xs ys : List Edge) :
    descend p (xs ++ ys) = descend (descend p xs) ys :=
  List.foldl_append

theorem staysOff {p : Position} (inactive : p.reach = .no) (xs : List Edge) :
    (descend p xs).reach = .no := by
  induction xs generalizing p with
  | nil => exact inactive
  | cons e xs ih =>
    apply ih (p := enter p e)
    cases e <;> simp [enter,Staging.branches,inactive]

theorem skipped (decode cmd c left right f r s) (off keep : Steps α) (next) :
    compile decode cmd c (left ++ Edge.unevaluated :: right) f r s off keep next =
      some off := by
  have skip : (descend {} (left ++ Edge.unevaluated :: right)).reach = .no := by
    rw [compose]
    exact staysOff (p := enter (descend {} left) .unevaluated) rfl right
  simp [compile,skip]

theorem previous (p : Position) (ts : List Truth) :
    ((descend p (arm ts none)).reach != .no) = (Staging.arms (p.reach != .no) ts).2 := by
  induction ts generalizing p with
  | nil => rfl
  | cons t ts ih =>
    change ((descend (enter p (.branch t false)) (arm ts none)).reach != .no) = _
    rw [ih]
    cases e : p.reach <;> cases t <;> simp [Staging.arms,enter,Staging.branches,e] <;> rfl

theorem sameAction (decode cmd c path f r s) (off keep : Steps α) (next)
    (action : ThorShipPlan.Action) :
    compile decode {cmd with action} c path f r s off keep next =
      compile decode cmd c path f r s off keep next := rfl

theorem placed (decode cmd c path f r s) (off keep : Steps α) (next)
    {target} (valid : destination decode c.host cmd = some target)
    (active : (descend {} path).reach ≠ .no)
    (wanted : (descend {} path).reach = .maybe →
      (useAt (descend {} path) f target).need ≠ .optional) :
    compile decode cmd c path f r s off keep next =
      Static.compile (site c (profile cmd) (place (descend {} path) f target r) s)
        true off keep (resume next) := by
  have no : ¬((descend {} path).reach = .maybe ∧
      (useAt (descend {} path) f target).need = .optional) :=
    fun h => wanted h.1 h.2
  simp [compile,active,valid,place,no]

end Production.Standard.General.Source.Sequence.Fold.Placement


