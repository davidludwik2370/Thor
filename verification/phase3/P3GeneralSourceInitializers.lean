import P3GeneralSourceRebinding

/- File constants require results. File variables follow optional
   staging unless a directive requests a result. The body of a
   procedure belongs to a different lexical scope. -/
namespace Production.Standard.General.Source.Raw.Initial
open PartC (Site)
open Sequence.Fold
open ThorFrontParse (Tree)
set_option autoImplicit false

structure Root where
  unit : Frontend.Unit
  path : Catalog.Path
  term : Tree
  required : Bool

def fields := fold fun t (xs : Parts (List Tree)) =>
  let inside := xs.flatMap Prod.snd
  match (header t).kind with
  -- A type default and every nested dimension in it are conditional
  -- on omission at a particular call. No file-level job can demand it.
  | "Field" => if typeParameter t then [] else (child t "default").toList ++ inside
  | "ArrayType" => (child t "len").toList ++ inside
  | _ => inside

def positions (t : Tree) : List Tree := Id.run do
  match (header t).kind with
  | "When" => return (child t "cond").toList
  | "ExpressionStatement" =>
    let some c := child t "expr" | return []
    let some d := child c "callee" | return []
    if (header d).kind != "Directive" || (header d).name != "assert" then return []
    return ((group c "args").bind List.head?).toList
  | "Declaration" =>
    let values := (group t "values").getD []
    -- Calls in file variables may still demand host work. Runtime
    -- operands are never constants merely because the variable has
    -- a statically known value before the first hook.
    if variableGroup t then return (child t "type").toList.flatMap fields
    return values.flatMap fun v =>
      if (header v).kind == "Procedure" then (child v "type").toList.flatMap fields
      else v :: fields v
  | _ => return []

def roots (s : Universe) : Option (List Root) := do
  let byFile ← s.files.mapM fun (u,t) => do
    let xs ← items u [] t []
    return xs.flatMap fun x =>
      let terms := if variableGroup x.item then (group x.item "values").getD [] else []
      ((positions x.item).map fun t => Root.mk u x.path t true) ++
        terms.map fun t => Root.mk u x.path t false
  return byFile.flatten

-- A finite source has finitely many application sites. This measures
-- possible substitutions, independent of how long their bodies run.
def sites (r : Root) := fold (fun t (xs : Parts (List Site)) =>
  let children := xs.flatMap Prod.snd
  if (header t).kind == "Call" then site r.unit t :: children else children) r.term

def operand (s : Universe) (a : Catalog.Answers) (r : Root) : Option Operand :=
  let read := fun base => Body.Switch.elaborate r.unit (Startup.Data.reader s a r.unit base) r.term
  read (outermost s a) <|> do
    -- A host job may share an expression with an ordinary slot read.
    -- Supply the slot's type and identity, never its initial contents.
    guard (!r.required)
    let xs ← Startup.Data.layout s a (← Startup.Data.inventory s a)
    read (Startup.Data.scope s a xs)

-- Demand guards here are static. An earlier guard can suppress later
-- work. An unknown guard cannot be treated as a runtime choice.
def chosen : Compile.Guards → Option Bool
  | [] => some true
  | (x,b)::gs => do
    let .data (.flag v) ← Compile.read [] x ScalarOp.boolean | none
    if b == v then chosen gs else some false

def first : List Compile.Request → Option Compile.Request
  | [] => none
  | j::js => do
    if ← chosen j.path then return j else first js

theorem onPath {js j} (hit : first js = some j) : j ∈ js ∧ chosen j.path = some true := by
  induction js with
  | nil => contradiction
  | cons x xs ih =>
    rw [first] at hit
    cases h : chosen x.path with
    | none => simp [h] at hit
    | some b =>
      cases b <;> simp [h] at hit
      · exact ⟨List.mem_cons_of_mem _ (ih hit).1,(ih hit).2⟩
      · subst x; exact ⟨List.mem_cons_self,h⟩

-- A static choice may need a job before its selected result even
-- has a type. Ask for just the first outstanding input, never use
-- that input as the value of the choice. Ordinary scans take over
-- as soon as the active expression can be elaborated.
def caseInputs (t : Tree) : Option (List Tree) := do
  if (header t).kind == "CaseComparison" then return [← child t "expr"]
  if (header t).kind == "Binary" && ["..<","..="].contains (header t).op then
    return [← child t "left",← child t "right"]
  return [t]

def prerequisite (u : Frontend.Unit) (read : Tree → Option Constant) (t : Tree) :
    Option Tree := do
  let e ← Body.Switch.surface t "CompileSwitchExpr"
  let [other] := e.rows.filter (·.tests.isEmpty) | none
  if let some x := e.selector then
    if (read x).isNone then return x
  let key ← e.selector.mapM read
  for arm in e.rows do
    for label in arm.tests do
      match Body.Switch.staticTest u read key label with
      | some true => return arm.body
      | some false => continue
      | none => return ← (← caseInputs label).find? (fun x => (read x).isNone)
  return other.body

def demand (s : Universe) (a : Catalog.Answers) (r : Root) : Option Operand := do
  if let some value := operand s a r then return value
  let read := closedScalar s a a r.unit
  let needed ← Body.Switch.visit (α := Tree)
    (fun t xs => if (header t).kind == "Paren" then role t xs "expr" else some t)
    (fun t below => do
      guard ((Body.Switch.feature "CompileSwitchExpr" t).isSome)
      below (← prerequisite r.unit read t)) r.term
  guard (needed.span != r.term.span)
  operand s a {r with term := needed}

def next (s : Universe) (a : Catalog.Answers) (cmd : Argv.Command) (r : Root) :
    Option Compile.Request := do
  guard (Catalog.active a r.path == some true)
  let x ← demand s a r
  let js ← Compile.scan (Compile.mode cmd) x {owner := (site r.unit r.term,[]),path := []}
  let j ← first (js.filter fun j => r.required || j.explicitAt.isSome ||
    j.call.direct.any (fun d => Stage.enabled (Stage.mode cmd) d.head.pureFn))
  guard ((sites r).contains j.site && (s.computed.lookup j.site).isNone)
  return j

theorem retained {s a cmd r j} (hit : next s a cmd r = some j) :
    Catalog.active a r.path = some true ∧ chosen j.path = some true ∧
      j.site ∈ sites r ∧ s.computed.lookup j.site = none := by
  simp only [next,Bind.bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
  obtain ⟨_,active,_,_,_,_,_,found,_,fresh,rfl⟩ := hit
  exact ⟨by simpa [guard] using active,(onPath found).2,by simpa [guard] using fresh⟩

end Production.Standard.General.Source.Raw.Initial
