import P3GeneralSourceDelivery

/- File-level diagnostics after static selection and host work. A missing
   evaluation rule is never itself an error. Only a resolved conflict
   contributes a site. All locations refer to the original project. -/
namespace Production.Standard.General.Source.Raw.Startup.Fault
open PartC (Site)
open Sequence.Fold
open Data (Variable)
set_option autoImplicit false

-- Direct copies can form an invalid declaration cycle before *any*
-- member of the cycle has a type. In particular this judgment cannot
-- require a successful storage layout. Follow declarations by identity
-- and only the branch selected by a compile-time conditional.
def copyOf (s : Universe) (a : Catalog.Answers) (v : Variable) : Option Site := do
  let u := v.unit
  Body.Switch.visit (α := Site) (fun t xs => do
    match (header t).kind with
    | "Ident" | "Selector" =>
      let .inr e ← binding s a u t | none
      return e.site
    | "Paren" => role t xs "expr"
    | "WhenExpr" =>
      let b ← (← closedScalar s a a u (← child t "cond")).flag?
      role t xs (if b then "x" else "y")
    | _ => none) (fun t visit => do
      let arm ← Body.Switch.resolveArm u t (closedScalar s a a u)
      let [only] ← Body.Switch.results arm | none
      visit only) (← v.initializer?)

abbrev Copies := List (Site × Site)

-- A chain leading into a cycle is not itself part of the cycle.
-- A simple path cannot visit more distinct binders than there are
-- edges. Taking one edge is mandatory even for a self-reference.
def returnsTo (edges : Copies) (root : Site) : Nat → Site → Bool
  | 0,_ => false
  | n+1,k => match edges.lookup k with
    | none => false
    | some next => next == root || returnsTo edges root n next

inductive Path (edges : Copies) : Site → Site → Prop where
  | edge {k t} : edges.lookup k = some t → Path edges k t
  | via {k t endKey} : edges.lookup k = some t → Path edges t endKey → Path edges k endKey

theorem actualCycle {edges root n k} (ok : returnsTo edges root n k) : Path edges k root := by
  induction n generalizing k with
  | zero => contradiction
  | succ n ih =>
    rw [returnsTo] at ok
    split at ok
    · contradiction
    · rename_i next step
      rcases Bool.or_eq_true_iff.mp ok with same | later
      · exact .edge (beq_iff_eq.mp same ▸ step)
      · exact .via step (ih later)

-- A retained Odin-context call has no context at file scope. Suppression
-- by #runtime and mode selection matter here. An unsettled, potentially
-- foldable call must remain open. Unknown arguments or callee bodies
-- cannot be assumed eligible for execution.
def retained (s : Universe) (cmd : Argv.Command) (jobs : List Compile.Request)
    (d : Direct) : Bool :=
  !Stage.enabled (Stage.mode cmd) d.head.pureFn ||
    !jobs.any (fun j => j.call.atCall == d.atCall &&
      j.args.all (Compile.closed (s := s) (cmd := cmd) [] false))

-- Ordinary multi-output procedures need a pack consumer. A result with
-- an optional presence indicator has a separate omission rule.
def needsPack (s : Universe) (a : Catalog.Answers) (x : Operand) : Option Site := do
  let .call d _ := x | none
  guard (d.head.outputs.length != 1)
  let decl ← declared s a d.head.key.1
  let (sig,body) ← decl.routine
  guard (!decl.unit.pieces.any fun tk =>
    sig.span.1 ≤ tk.pos && tk.pos < body.span.1 &&
    ["optional_ok","optional_allocator_error"].contains (ThorFrontParse.txt tk))
  return d.atCall

-- Positive evidence for an incompatible scalar assignment. An
-- unsupported representation or an unresolved type supplies no cause.
def scalarMismatch (ty : Ground) (c : Constant) : Bool :=
  [Ground.native "bool",.native "int",.native "string"].contains ty &&
    [Ground.native "bool",.native "int",.native "string"].contains c.defaultType &&
    (c.asType ty).isNone

def conflicts (s : Universe) (a : Catalog.Answers) (cmd : Argv.Command)
    (base : Lexical) (v : Variable) : List Site := Id.run do
  let some t := v.initializer? | return []
  let some x := Data.expression s a base v | return []
  if x.explicitJob then return []
  let some jobs := Compile.scan (Compile.mode cmd) x {owner := (v.key,[]),path := []} | return []
  let context := x.targets.filterMap fun d =>
    if d.head.convention == "odin" && retained s cmd jobs d then some d.atCall else none
  if !context.isEmpty then return context
  if let some k := needsPack s a x then return [k]
  if let some (some ty) := Data.declaredType s a v then
    if let .exact c := x then
      if ["Literal","Ident"].contains (header t).kind && scalarMismatch ty c then
        return [site v.unit t]
  return []

def sites (s : Universe) (a : Catalog.Answers) (cmd : Argv.Command) (vs : List Variable) :=
  let edges := vs.filterMap fun v => (copyOf s a v).map (fun k => (v.key,k))
  let base := Data.scope s a ((Data.layout s a vs).getD [])
  vs.flatMap fun v =>
    if returnsTo edges v.key edges.length v.key then [v.key]
    else conflicts s a cmd base v

def reason (p : Site) : Cause := ⟨"check","program-odin",p,[]⟩

def diagnose (s : Universe) (i : Origins.Prepared) : Option (Cause × List Cause) := do
  let .ready := Check.early s | none
  let a := Question.answers (← Question.solve s)
  let .ready := Check.enabledFiles s a i.command | none
  guard (Body.ordered s.project a)
  let vs ← Data.inventory s a
  let first :: rest := (sites s a (Requests.project i.command) vs).eraseDups | none
  return (reason first,rest.map reason)

theorem located {s i c cs} (ok : diagnose s i = some (c,cs)) :
    ∃ ds vs p ps, Question.solve s = some ds ∧ Data.inventory s (Question.answers ds) = some vs ∧
      (sites s (Question.answers ds) (Requests.project i.command) vs).eraseDups = p::ps ∧
      c = reason p ∧ cs = ps.map reason := by
  unfold diagnose at ok
  split at ok <;> try contradiction
  simp only [Bind.bind,Option.bind_eq_some_iff] at ok
  obtain ⟨ds,solved,ok⟩ := ok
  split at ok <;> try contradiction
  simp only [Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,vs,found,ok⟩ := ok
  split at ok <;> try contradiction
  cases Option.some.inj ok
  exact ⟨ds,vs,_,_,solved,found,by assumption,rfl,rfl⟩

end Production.Standard.General.Source.Raw.Startup.Fault
