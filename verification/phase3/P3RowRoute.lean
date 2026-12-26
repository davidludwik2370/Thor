import P3RowInterface

namespace Production.Standard.Contracts.Rows.Caller
open PartC
set_option autoImplicit false

inductive Judgment where
  | accepted (helpers : Helpers) (scripts : List (List Op))
  | invalid (cause : Cause)

def Judgment.plan : Judgment → Flow.Plan
  | .accepted helpers scripts => .accept (runtime helpers scripts)
  | .invalid cause => .reject cause []

def Judgment.error? : Judgment → Option Cause
  | .accepted .. => none
  | .invalid cause => some cause

def bindFile (f : Packages.Page) : Option (Helpers × List Stmt) := do
  guard (f.name == "main" && f.imports.isEmpty)
  let hs ← procedures f
  guard (!hs.isEmpty)
  let main ← f.declarations.lookup "main"
  let [kw,args,block] := main.rhs | none
  guard (kw.text == "proc" && args.text == "(" && args.body.isEmpty && block.text == "{")
  let stmts ← parse f.weight ⟨hs,[],f.fmt⟩ (lines block.body)
  return (hs,stmts)

def inspect : Helpers → Option (List Cause)
  | [] => some []
  | (_,p)::ps => do return (← audit p) ++ (← inspect ps)

def decideFile (f : Packages.Page) : Option Judgment := do
  let (hs,stmts) ← bindFile f
  let failures ← inspect hs
  match failures with
  | [c] => return .invalid c
  | [] =>
    match paths f.weight stmts with
    | .error none => none
    | .error (some c) => return .invalid c
    | .ok scripts => return .accepted hs scripts
  | _ => none

def derive (c : Packages.Context) (entry : String) (q : Physical.Walk) :
    Option Judgment := do
  guard q.pending.isEmpty
  let [e] := q.sources | none
  let f ← Packages.page c e
  guard (f.dir == entry)
  decideFile f

def dispatch (c : Packages.Context) (entry : String) (q : Physical.Walk)
    (next : Flow.Plan) : Flow.Plan :=
  ((derive c entry q).map Judgment.plan).getD next

theorem noVerdict {c entry q} (miss : derive c entry q = none) (next : Flow.Plan) :
    dispatch c entry q next = next := by simp [dispatch,miss]

theorem inspected {hs : Helpers} (hit : inspect hs = some []) :
    ∀ pair ∈ hs, audit pair.2 = some [] := by
  induction hs with
  | nil => simp
  | cons head tail ih =>
    simp [inspect,Option.bind_eq_some_iff] at hit
    intro pair mem
    rcases List.mem_cons.mp mem with rfl | m
    · exact hit.1
    · exact ih hit.2 pair m

theorem clean {f hs scripts} (hit : decideFile f = some (.accepted hs scripts)) :
    ∀ pair ∈ hs, audit pair.2 = some [] := by
  unfold decideFile at hit
  obtain ⟨⟨entries,stmts⟩,_,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨failures,checked,found⟩ := Option.bind_eq_some_iff.mp rest
  cases failures with
  | cons c cs => cases cs <;> simp at found
  | nil =>
    change (match paths f.weight stmts with
      | .error none => none
      | .error (some cause) => some (Judgment.invalid cause)
      | .ok items => some (.accepted entries items)) = _ at found
    cases r : paths f.weight stmts with
    | error e => cases e <;> simp [r] at found
    | ok code =>
      simp [r] at found
      rw [← found.1]
      exact inspected checked

end Production.Standard.Contracts.Rows.Caller
