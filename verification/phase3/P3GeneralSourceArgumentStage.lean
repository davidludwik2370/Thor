import P3GeneralSourcePrerequisites

/- A call at a scalar value parameter can affect which declaration is
   selected. Resolve the children in the caller, discharge their ordinary
   staging requests, then resume the *same* overload and placement rules.
   No evaluation of the outer call is required to select it. -/
namespace Production.Standard.General.Source.Raw.Compile.Arguments
open PartC (Site Callee)
open ThorFrontParse (Tree)
open Sequence.Fold Resolved.Core
set_option autoImplicit false

-- A slot read keeps its term. Insufficient evidence for a scheduled
-- scalar is a gap, never a reason to choose the runtime alternative.
variable {s : Universe} {cmd : Argv.Command}

-- A call excluded by the staging policy (including a pure fn in
-- debug mode) has no job. Its result stays a runtime operand. Do not
-- descend into a scheduled call, whose helper owns the inner work.
def hasRuntimeCall (jobs : List Site) : Operand → Bool
  | .call d _ => !jobs.contains d.atCall
  | .directive _ _ x => hasRuntimeCall jobs x
  | .compute _ _ xs => xs.any (hasRuntimeCall jobs)
  | .series op _ xs => !op.query && xs.any (hasRuntimeCall jobs)
  | .choice .. | .unwrap .. | .dispatch .. => true
  | _ => false

def supply (rs : Body.Rows s cmd) (owner : Callee) (jobs : List Site) (saved : Saved)
    (portion : Site × Operand.Actual) : Option (Site × Operand.Actual) := do
  let (p,arg) := portion
  let x ← arg.term
  if !closed rs false x || hasRuntimeCall jobs x then return portion
  let ty ← x.known
  let got ← readWith (bounds s cmd) (receipts saved owner) x ty
  let exact := Constant.typed ty got
  let _ ← ScalarInput.bind ty exact
  let layout ← Operand.plan (files := s.files.map Prod.fst) (cmd := cmd)
    [owner] x (p,[(ty,.value)])
  guard layout.transfers.isEmpty
  -- Substitution removes execution, never the original uses. In
  -- particular the erased operand can itself request an instance.
  return (p,substitute arg x exact)

theorem retained {rs : Body.Rows s cmd} {arg : Operand.Actual} {x}
    (term : arg.term = some x) (live : closed rs false x = false) (p owner jobs saved) :
    supply rs owner jobs saved (p,arg) = some (p,arg) := by
  simp [supply,term,live]

-- Every inserted constant comes from the reader for this caller.
-- Its representation and the replacement in both views must agree.
theorem supplied {rs : Body.Rows s cmd} {arg : Operand.Actual} {x p q owner jobs saved out}
    (term : arg.term = some x) (static : closed rs false x)
    (scheduled : hasRuntimeCall jobs x = false)
    (ok : supply rs owner jobs saved (p,arg) = some (q,out)) :
    q = p ∧ ∃ ty got image, x.known = some ty ∧
      readWith (bounds s cmd) (receipts saved owner) x ty = some got ∧
      ScalarInput.bind ty (.typed ty got) = some image ∧
      out.info = .exact (.typed ty got) ∧ out.term = some (.exact (.typed ty got)) := by
  simp only [supply,term,static,scheduled,Bool.not_true,Bool.false_or,
    Bool.false_eq_true,ite_false,Option.bind_some,Option.bind_eq_some_iff,
    bind,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨ty,known,got,read,image,encoded,_,_,_,_,rfl,rfl⟩ := ok
  exact ⟨rfl,ty,got,image,known,read,encoded,rfl,rfl⟩

theorem separate {rs : Body.Rows s cmd} {owner other : Callee}
    (diff : other ≠ owner) (p xs jobs saved arg) :
    supply rs owner jobs (((other,p),xs)::saved) arg = supply rs owner jobs saved arg := by
  simp only [supply,isolated diff]

private def finish (c : Body.Context) (t : Tree) (receiver : Operand.Receiver)
    (args : Operand.Actuals) (ids : List Nat) (rs : Body.Rows c.src c.cmd)
    (sites : List Site) (saved : Saved) : Option Operand := do
  let updated ← args.zipIdx.mapM fun (arg,i) =>
    if ids.contains i then supply rs c.head.key sites saved arg else some arg
  choose c t receiver updated

-- Keep the job order of *all* children, even when just one supplied
-- position controls inference. A retained child can itself contain a
-- mandatory job. Bodies come only from the active source declarations.
def prepare (c : Body.Context) (t : Tree) (receiver : Operand.Receiver)
    (args : Operand.Actuals) (path : Guards) (suppress : Bool)
    (prior : List (Operand × Frame) := []) :
    Option (List Nat × Body.Rows c.src c.cmd × List Site × List Request) := do
  let ids ← waiting c.unit t args receiver
  guard (!ids.isEmpty)
  let terms := args.filterMap (·.2.term)
  let seen ← prior.mapM fun (x,f) => scan (mode c.cmd) x f
  let rs ← Initial.graph c.src c.answers c.cmd
    (seen.flatten.flatMap Request.directs ++ terms.flatMap Operand.targets)
  let inner ← queued rs
  let frame : Frame := {owner := c.head.key, path, suppress}
  let scans ← terms.mapM fun x => scan (mode c.cmd) x frame
  let tasks := inner ++ (seen.flatten ++ scans.flatten).filter fun j => policy rs j != .retain
  guard (tasks.map Request.key).Nodup
  let sites := scans.flatten.filterMap fun j =>
    if policy rs j == .execute .value then some j.call.atCall else none
  return (ids,rs,sites,tasks)

-- An enclosing expression can resume at the same site with the
-- operands and receipts derived for its children. Resume filters out
-- completed dependencies by the owner's instance and occurrence.
def after (c : Body.Context) (env : Lexical) (t : Tree) (parts : Parts (Option Operand))
    (path : Guards) (suppress : Bool) (previous : Saved) (next : Operand → Saved → Script) : Script :=
  match operands c env t parts with
  | none => .gap
  | some (receiver,args) =>
    match prepare c t receiver args path suppress with
    | none => .gap
    | some (ids,rs,sites,tasks) =>
      resume rs (fun saved =>
        match finish c t receiver args ids rs sites saved with
        | some x => next x saved
        | none => .gap) tasks previous

def resolve (c : Body.Context) (env : Lexical) (t : Tree) (path : Guards) (suppress : Bool)
    (next : Operand → Saved → Script) : Script :=
  match group t "args" with
  | none => .gap
  | some nodes => after c env t (nodes.map fun x => (x,Body.expression c env x))
      path suppress [] next

-- The result is still an ordinary operand. Placement, demands from
-- its caller and the statically checked references remain separate.
def place (c : Body.Context) (env : Lexical) (t : Tree) (path : Guards) (suppress : Bool)
    (want : Wiring.Pack) (mask : List Bool) (next : Body.Piece c → Saved → Script) : Script :=
  let use := fun x saved =>
    match Body.place c (site c.unit t) x want mask with
    | some piece => next piece saved
    | none => Script.gap
  match Body.expression c env t with
  | some x => use x []
  | none => resolve c env t path suppress use

end Production.Standard.General.Source.Raw.Compile.Arguments
