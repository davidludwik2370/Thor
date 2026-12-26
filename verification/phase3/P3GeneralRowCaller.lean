import P3GeneralContractProgram
import P3RowPlan

/- A row caller has the same lexical binding sites as the source reader.
   Capture every argument and every possible body exit before interpreting
   effects. This checks ownership only. The general typed tree still runs
   the actual loops, reads, calls and output operations. -/
namespace Production.Standard.General.Reference.Surface.Ownership.Batch
open PartC Contracts Contracts.Rows
set_option autoImplicit false

-- A header read does not follow any element reference. In particular
-- len(a) after a drain observes the still-owned outer header.
inductive Instruction where
  | act (cmd : Caller.Stmt)
  | measure (x : Caller.Use)
  | test (neg : Bool) (cond : Caller.Condition) (yes no : List Instruction)

def measure (s : Caller.Scope) (xs : Terms) : Option Caller.Use := do
  let [ns,dot,fn,args] := xs | none
  guard (s.fmt && ns.text == "fmt" && dot.text == "." &&
    fn.text == "println" && args.text == "(")
  let [len,parens] := args.body | none
  guard (len.text == "len" && parens.text == "(")
  let [x] := parens.body | none
  let dest ← s.locals.lookup x.text
  guard (dest.kind == .table || dest.kind == .slice)
  return ⟨dest.key,x.site⟩

abbrev ReadStatement := Caller.Scope → Terms → Option (Caller.Stmt × Caller.Scope)

def programWith (statement : ReadStatement) : Nat → Caller.Scope → List Terms → Option (List Instruction)
  | _,_,[] => some []
  | 0,_,_::_ => none
  | n+1,s,xs::rest => do
    let kw::ts := xs | none
    if kw.text == "if" then
      let args := ts.takeWhile (·.text != "{")
      let b::after := ts.drop args.length | none
      let (neg,test) ← Caller.condition s args
      let yes ← programWith statement n s (lines b.body)
      let no ← match after with
        | [] => some []
        | [k,other] => do
          guard (k.text == "else" && other.text == "{")
          programWith statement n s (lines other.body)
        | _ => none
      return .test neg test yes no :: (← programWith statement n s rest)
    if let some u := measure s xs then
      return .measure u :: (← programWith statement n s rest)
    let (cmd,next) ← statement s xs
    return .act cmd :: (← programWith statement n next rest)

def program := programWith Caller.statement

def accessible (s : Caller.Frame) (x : Caller.Use) : Check Unit := do
  match ← s.fetch x with
  | .owner _ | .table .. | .drained _ => return ()
  | .aliasRow outer =>
    match ← s.fetch ⟨outer,x.site⟩ with
    | .table _ true => return ()
    | .drained p => Contracts.reject x.site [p] "contract-drain"
    | _ => outside
  | _ => outside

def action (s : Caller.Frame) (cmd : Caller.Stmt) : Check (List Caller.Frame) := do
  -- An alias survives as a binding even when the caller has handed the
  -- last owner away. Check it against its current parent on each use.
  match cmd with
  | .print p k _ | .store p k .. => accessible s ⟨k,p⟩
  | _ => pure ()
  Caller.simple s cmd

-- Preserve the parent defer stack across a nested lexical arm. Source
-- order governs evaluation and scheduling. Release in reverse order.
def finish (parent s : Caller.Frame) : Check Caller.Frame := do
  let t ← s.pending.foldlM (fun t job => Caller.dispose t job.1 job.2) s
  return {t with pending := parent.pending}

-- Keep the same block and cleanup order for source judgments with
-- additional facts about the storage of local declarations.
abbrev Act := Caller.Frame → Caller.Stmt → Check (List Caller.Frame)
abbrev Select := Caller.Frame → Caller.Condition → Check (List (Bool × Caller.Frame))

def walkWith (step : Act) (choose : Select) : Nat → List Instruction → Caller.Frame → Check (List Caller.Frame)
  | 0,_,_ => outside
  | n+1,code,parent => do
    let xs ← code.foldlM (fun paths instr => do
      let next ← paths.mapM fun s => do
        match instr with
        | .act cmd => step s cmd
        | .measure u =>
          accessible s u
          return [s]
        | .test neg cond yes no =>
          let groups ← (← choose s cond).mapM fun (b,t) =>
            walkWith step choose n (if b != neg then yes else no) t
          return groups.flatten
      return next.flatten) [{parent with pending := []}]
    xs.mapM (finish parent)

def branches := walkWith action Caller.select

def checkedCaller (root : Header) (helpers : Caller.Helpers) :
    Check (List Caller.Frame) := do
  let fmt := (Opened.resolve Opened.core root.opened "fmt" (some "println")).any
    (fun d => d.site.1 == "core:fmt/println")
  let code ← obtain? (program root.weight ⟨helpers,[],fmt⟩ (lines root.body))
  let states ← branches root.weight code {}
  -- A proc can leave allocations outstanding. Keep them in the
  -- observation and the cleanup report. Do not impose fn's stricter
  -- named-owner rule on proc or mistake a leak for an invalid call.
  require (!states.isEmpty && states.all (·.pending.isEmpty))
  return states

-- A live alias binding alone does not hold a release obligation. Only
-- the most recent state of each owner counts.
def outstanding (s : Caller.Frame) : List Site :=
  (s.vars.map Prod.fst).eraseDups.filter (fun k => !(s.vars.lookup k).any Caller.released)

theorem completeIff {s : Caller.Frame} :
    Caller.complete s = true ↔ s.pending = [] ∧ outstanding s = [] := by
  simp [Caller.complete, outstanding, List.filter_eq_nil_iff, List.all_eq_true]

end Production.Standard.General.Reference.Surface.Ownership.Batch
