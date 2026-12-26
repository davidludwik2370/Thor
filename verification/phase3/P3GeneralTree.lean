import P3GeneralLink
import P3Operands
import P3GeneralStatements

/- A resolved tree. Keys are independently resolved declarations.
   There is no constructor taking a function on source syntax, a compiler
   result, a trace, a verdict or a recursion budget. A primitive receives
   only completed operand values. Lazy forms have their own clauses. -/
namespace Production.Standard.General.Resolved
open PartC Control
set_option autoImplicit false

inductive Tree (α op : Type) where
  | literal (value : α)
  | name (key : Callee)
  | list (args : List (Tree α op))
  | primitive (atUse : Site) (operation : op) (args : List (Tree α op))
  | gather (atUse : Site) (dest : Calls.Gather.Shape) (cursor : Callee) (lo hi : Tree α op)
      (inclusive : Bool) (row : Tree α op)
  | direct (atUse : Site) (key : Callee) (args : List (Tree α op))
  | callback (atUse : Site) (checked : Bool) (target : Tree α op) (args : List (Tree α op))
  | assign (atUse : Site) (lhs rhs : List (Tree α op))
  | thenDo (first rest : Tree α op)
  | local (binders : List Callee) (init rest : Tree α op)
  | ensure (rest cleanup : Tree α op)
  | conditional (test yes no : Tree α op)
  | select (label : Site) (arms : List (Option (Tree α op) × Tree α op))
      (absent : Tree α op)
  | statementSwitch (label : Site) (arms : List (Option (Tree α op) × Tree α op))
  | trapAt (site : Site) (message : String)
  | namedReturn (site : Site) (targets args : List (Tree α op))
  | label (name : Site) (body : Tree α op)
  | loop (label : Site) (test body post : Tree α op)
  | ret (atUse : Site) (results : List (Tree α op))
  | leave (atUse label : Site)
  | again (atUse label : Site)
  | fall (atUse label : Site)

variable {α op β : Type}
structure Operations (α op : Type) where
  prim : Site → op → List α → Term α
  write : Site → α → α → Term α
  truth : List α → Bool
  target : List α → Option Callee
  domain : Bool → List α → Option (Nat × (Nat → α))
  finishRows : Site → Calls.Gather.Shape → List α → Term α
  -- Logical origin can change at a binding without changing its bytes.
  -- The ordinary value evaluator leaves all values untouched.
  bindLocal : Slot → α → α := fun _ x => x

-- Values of mutable names are locations. Creating and ending their
-- storage use the same explicit operations as other heap traffic.
abbrev Env (α : Type) := List (Slot × α)

def read (env : Env α) (key : Callee) :=
  (env.find? (fun v => v.1.declared == key)).map Prod.snd

def extend (env : Env α) (keys : List Callee) (vs : List α) (n : Nat)
    (localize : Slot → α → α := fun _ x => x) : Option (Env α) :=
  if keys.length = vs.length then
    some ((keys.zip vs).map (fun (key,v) => (slot key false n,localize (slot key false n) v)) ++ env)
  else none

def malformed (why : String) : Term α := .action (.stop (.failed why))

-- The visit stream is consumed incrementally. A row returns a decision
-- and an element. The rejected arm has an inert payload. Its producer
-- is never evaluated. Failure escapes the bind before any later visit.
def gatherRows (o : Operations α op) (p : Site) (dest : Calls.Gather.Shape) (visit : Nat → Term α) :
    Nat → Nat → List α → Term α
  | 0,_,rev => o.finishRows p dest rev.reverse
  | n+1,i,rev => .bind (visit i) fun
    | [b,x] => gatherRows o p dest visit n (i+1) (if o.truth [b] then x::rev else rev)
    | _ => malformed "comprehension row"

-- Mutual structural recursion over the tree and its immediate children.
-- Executing a call consults a table later, so this definition does
-- not unfold recursion or require call-graph acyclicity.
mutual
def eval (o : Operations α op) (env : Env α) : Tree α op → Term α
  | .literal x => values [x]
  | .name key => match read env key with
    | some x => values [x]
    | none => malformed "unbound resolved slot"
  | .list args => Control.ordered (children o env args)
  | .primitive site op args => .bind (Control.ordered (children o env args)) (o.prim site op)
  | .gather p dest cursor lo hi incl row =>
    .bind (Control.ordered [eval o env lo,eval o env hi]) fun bounds =>
      match o.domain incl bounds with
      | none => malformed "comprehension domain"
      | some (count,atIndex) =>
        let visit := fun i => Term.fresh fun n =>
          eval o ((slot cursor false n,atIndex i)::env) row
        gatherRows o p dest visit count 0 []
  | .direct site key args => invokeAt key site (children o env args)
  | .callback site checked target args =>
    indirect checked o.target (eval o env target) site (children o env args)
  | .assign site lhs rhs => assign (o.write site) (children o env lhs) (children o env rhs)
  | .thenDo a b => sequence (eval o env a) (eval o env b)
  | .local keys init rest =>
    declare (eval o env init) fun vs n =>
      match extend env keys vs n o.bindLocal with
      | some next => eval o next rest
      | none => malformed "binding arity"
  | .ensure rest cleanup => .ensure (eval o env rest) (fun _ => eval o env cleanup)
  | .conditional test yes no => branch o.truth (eval o env test) (eval o env yes) (eval o env no)
  | .select label arms absent =>
    labelled label (search label o.truth (alternatives o env arms) (eval o env absent))
  | .statementSwitch label arms =>
    labelled label (search label o.truth (alternatives o env arms) skip)
  | .trapAt site msg => trap site msg
  | .namedReturn site targets args =>
    .bind (Control.ordered (children o env targets)) fun dst =>
      saveResults site (commit (o.write site) dst) (children o env args)
  | .label name body => labelled name (eval o env body)
  | .loop label test body post =>
    whileDo label o.truth (eval o env test) (eval o env body) (eval o env post)
  | .ret site args => returning site (children o env args)
  | .leave site label => .finish (.leave site label)
  | .again site label => .finish (.again site label)
  | .fall site label => .finish (.fall site label)
def children (o : Operations α op) (env : Env α) : List (Tree α op) → List (Term α)
  | [] => []
  | a::as => eval o env a :: children o env as
def alternatives (o : Operations α op) (env : Env α) :
    List (Option (Tree α op) × Tree α op) → List (Arm α)
  | [] => []
  | (none,body)::xs => ⟨none,eval o env body⟩ :: alternatives o env xs
  | (some test,body)::xs =>
    ⟨some (eval o env test),eval o env body⟩ :: alternatives o env xs
end

structure Declaration (α op β : Type) where
  head : Linking.Head β
  body : Tree α op

def frame (params : List (Linking.Input α β)) : Env α :=
  params.map (fun x => (x.storage,x.value))

def link (o : Operations α op) (d : Declaration α op β) : Linking.Definition α β :=
  ⟨d.head,fun _ params _ => eval o (frame params) d.body⟩

def graph (o : Operations α op) (files : List (List (Declaration α op β))) :=
  files.map (List.map (link o))

theorem nearer (scope : Env α) (key : Callee) (n : Nat) (v : α) :
    ∃ next, extend scope [key] [v] n = some next ∧ read next key = some v := by
  simp [extend,read,slot]

theorem lexical {scope next : Env α} {key names vs n}
    (entry : extend scope names vs n = some next) (other : key ∉ names) :
    read next key = read scope key := by
  unfold extend at entry
  split at entry
  · cases entry
    induction names generalizing vs with
    | nil => simp
    | cons name names ih =>
      cases vs with
      | nil => simp
      | cons v vs =>
        simp only [List.mem_cons,not_or] at other
        simp [read,slot,Ne.symm other.1] at *
        apply ih other.2
        assumption
  · contradiction

theorem descend (o : Operations α op) (scope : Env α) (args : List (Tree α op)) :
    children o scope args = args.map (eval o scope) := by
  induction args with
  | nil => rfl
  | cons a rest ih => simp [children,ih]

theorem declareIn {o : Operations α op} {scope next : Env α} {p : Project α}
    {init h n xs vs k j keys rest ys r t l}
    (first : Runs p (eval o scope init) h n xs (.normal vs) k j)
    (extendScope : extend scope keys vs j o.bindLocal = some next)
    (after : Runs p (eval o next rest) k (j+1) ys r t l) :
    Runs p (eval o scope (.local keys init rest)) h n (xs ++ ys) r t l := by
  rw [eval]
  apply declared first
  simpa [extendScope] using after

theorem call {o : Operations α op} {scope : Env α} {p : Project α}
    {files : List (List (Declaration α op β))}
    {key d site args h n xs groups k j locals ys pos vs t l}
    (linked : p.table = Linking.table (graph o files))
    (found : Linking.resolve (graph o files) key = some (link o d))
    (inputs : Arguments p (children o scope args) h n xs groups k j)
    (entered : d.head.enter groups.flatten j = some locals)
    (body : Runs p (eval o (frame locals) d.body) k (j+1) ys (.ret pos vs) t l) :
    Runs p (eval o scope (.direct site key args)) h n (xs ++ ys) (.normal vs) t l := by
  rw [eval]
  exact Linking.linked linked found inputs entered body

end Production.Standard.General.Resolved
