import P3GeneralSpecCustody
import P3GeneralSpecVisits
import P3GeneralSpecSorted
import P3GeneralSpecBindings

/- One boundary between subderivations. The lexical frame and demand travel
   down. Result positions, permissions, operations and obligations travel
   back up. Terms describe effects, they do not run an interpreter. -/
namespace Production.Standard.General.Spec.Calculus
open PartC Source Control Contexts
set_option autoImplicit false

abbrev Code := Term Value
abbrev Env := Resolved.Env Value
abbrev Eval := Env → Code

-- Operations of the target on individual values. No entry accepts
-- a source subtree, a continuation for an operand or a Thor judgment.
structure Machine where
  types : Native
  actions : Actions Value
  domain : Ground → Choice.Domain Value
  write : Site → Value → Value → Code
  cell : Slot → Ground → Value → Code
  allocator : Ground → Value → Value
  release : Ground → Option Value → Value → Code
  blank : Value
  zero : Ground → Value
  number : NumericCopy.Storage Value

structure Lex where
  head : Linking.Head Ground
  locals : Locals
  inDefer : Bool := false
  inGather : Bool := false
  breaks : List Site := []
  continues : List Site := []
  nextArm : Option Site := none
  tail : Bool := false
  -- Original declaration identity, including the specialization.
  constants : Callee → Option (Ground × Value) := fun _ => none

def Lex.operand (f : Lex) : Lex := { f with tail := false }
def Lex.enter (f : Lex) : Lex := { f with locals := [] :: f.locals }
def Lex.delay (f : Lex) : Lex :=
  { f.enter with inDefer := true, tail := false, breaks := [], continues := [], nextArm := none }

structure Input where
  here : Occurrence
  lex : Lex
  want : Expected
  groups : List Grouping

structure Meaning where
  produce : Eval
  access : List Authority
  effects : Effects.Trace := []
  compileTime : List Effect := []
  -- Only a whole-RHS result switch (possibly parenthesized) may
  -- signal that this assignment commits no values.
  maySkip : Bool := false
  stops : Bool := false
  source : NumericCopy.Producer := .operation
  -- The enclosing form determines which operands supply an anonymous
  -- argument. A root has no such consumer.
  argument : Bool := false
  -- Abrupt exits can become normal when caught by an enclosing
  -- construct. Distinct labels keep a nested break local to its owner.
  leaves : List Site := []
  falls : List Site := []

structure Child where
  input : Input
  output : Port
  meaning : Meaning

def clear : Authority := fun _ => none
def Child.raw (x : Child) := x.output.raw
def Child.edges (x : Child) := x.output.delivered
def Child.frame (x : Child) := x.input.lex
def Child.results (x : Child) := x.edges.map Edge.ty
def Child.payload (x : Child) := x.raw.zip x.meaning.access

def Child.eval (x : Child) (m : Machine) (e : Env) : Code :=
  .bind (x.meaning.produce e) fun vs =>
    if x.meaning.maySkip && vs.isEmpty then skip
    else distribute m.actions x.edges vs

-- Direct uses take charge of all positions of one operand before
-- evaluating its next sibling. Keeping the continuation inside the
-- operation is essential for unwinding a partly evaluated pack.
def Child.sources (x : Child) :=
  x.edges.map fun e => (e.ty, NumericCopy.origin x.meaning.source e)

def direct (m : Machine) (env : Env) (xs : List Child) : Code :=
  xs.foldr (fun x rest => .bind (x.eval m env) fun vs =>
    if x.meaning.maySkip && vs.isEmpty then skip
    else NumericCopy.prepared m.number x.sources vs rest) skip

def observe (m : Machine) (env : Env) (xs : List Child) (use : List Value → Code) : Code :=
  let rec observeOne (ts : List (Ground × NumericCopy.Origin)) (vs : List Value)
      (next : List Value → Code) : Code :=
    match ts,vs with
    | [],[] => next []
    | (t,a)::ts,v::vs => NumericCopy.observing m.number t a v fun held =>
        observeOne ts vs (fun rest => next (held::rest))
    | _,_ => Choice.bad
  xs.foldr (fun x next done => Term.bind (x.eval m env) fun vs =>
    observeOne x.sources vs (fun part => next fun rest => done (part ++ rest)))
    (fun done => done []) use

def Child.openAt (x : Child) (f : Lex) := x.frame = f
def operands (i : Input) (xs : List Child) := ∀ x ∈ xs, x.openAt i.lex.operand
def args (xs : List Child) (m : Machine) (e : Env) := xs.map fun x => x.eval m e
def ordinary (ts : List Ground) := ts.map fun t => Supply.typed t .value
def dataAt (ts : List Ground) : Grouping := ⟨.each (outputs ts),ts.length⟩
def stmts (n : Nat) : Grouping := ⟨.statements,n⟩
def bool : Ground := .native "bool"
def Input.site (i : Input) := i.here.atSource

def copies (p : Site) (es : List Edge) (promote := false) : Effects.Trace :=
  es.filterMap fun e => match e.role with
    | .constant | .value => some (p,.copy e.ty promote)
    | _ => none

-- The parent selects the retained operands. Static queries use [].
-- Dynamic alternatives retain both arms but run only the chosen one.
def join (xs : List Child) (run : Eval) (rights : List Authority := [])
    (own : Effects.Trace := []) (maySkip := false) (stops := false) : Meaning :=
  ⟨run,rights,(xs.flatMap (·.meaning.effects)) ++ own,xs.flatMap (·.meaning.compileTime),maySkip,stops,
    .operation,false,xs.flatMap (·.meaning.leaves),xs.flatMap (·.meaning.falls)⟩

-- A principal clause determines the raw pack. No consumer may choose
-- another result type or supply authority solely from a type annotation.
abbrev Clause (K : Type) := K → Input → List Child → List Supply → Meaning → Prop

-- The structural rule is independent of how many operations there are.
-- No user semantics are inserted here. The language judgment instantiates
-- it with the fixed clauses. The same immediate derivations justify
-- position, scope, port, order and dynamic continuations.
inductive Derivation {K : Type} (m : Machine) (sites : Forms.SiteContext)
    (clause : Clause K) : List Nat → Forms.Syntax K → Child → Prop where
  | node {path : List Nat} {tag : Forms.Tag K} {f : Lex} {w : Expected} {p : Port}
      {gs : List Grouping} {children : List (Forms.Syntax K × Child)} {out : Meaning} :
      Forms.origin sites path tag.atUse.atSource tag.atUse.rule = some (tag.atUse,tag.form) →
      Forms.grouped tag.atUse.rule tag.form gs →
      partition m.types w gs (children.map (·.2.output)) = some (children.map (·.2.input.want)) →
      (∀ j (h : j < children.length), Derivation m sites clause (j::path) children[j].1 children[j].2) →
      clause tag.syntaxData ⟨tag.atUse,f,w,gs⟩ (children.map Prod.snd) p.raw out →
      out.access.length = p.raw.length →
      (out.maySkip → w.use = .wholeAssignment ∧ p.raw ≠ []) →
      Pack m.types (w.positions.map Demand.need) p.raw p.delivered →
      Derivation m sites clause path (.node tag p gs (children.map Prod.fst))
        ⟨⟨tag.atUse,f,w,gs⟩,p,out⟩

-- Lexical storage has one logical identity per declaration. Allocate a
-- fresh cell on *each* dynamic entry. A discarded initializer still runs,
-- but creates neither an address nor a destructor.
def install (m : Machine) (key : Callee) (entry : Nat) :
    List Binder → List Edge → List Value → Env → List (Registration Value) →
    Eval → Code
  | [],[],[],env,rs,body => scope (fun s => match env.lookup s with
      | some a => match rs.find? (·.cell == s) with
        | some r => m.actions.read r.ty a
        | none => Choice.bad
      | none => Choice.bad) m.release rs.reverse (body env)
  | b::bs,t::ts,x::xs,env,rs,body =>
    if b.name == "_" then
      let rest := install m key entry bs ts xs env rs body
      if (Raw.numberKind t.ty).isSome && x != m.blank then sequence (m.number.release x) rest else rest
    else
      let s := slot (b.site,key.2) false entry
      let r := register m.types ⟨s,t.ty,clear,b.cleanup⟩ (m.allocator t.ty x)
      .bind (m.cell s t.ty x) fun
        | [address] => install m key entry bs ts xs ((s,address)::env) (r.toList ++ rs) body
        | _ => Choice.bad
  | _,_,_,_,_,_ => Choice.bad

def declareAt (m : Machine) (i : Input) (names : List Binder) (init : List Child)
    (body : Child) : Meaning :=
  let es := init.flatMap Child.edges
  let p := i.site
  join (init ++ [body]) (fun env =>
    declare (.expression (direct m env init)) fun vs entry =>
      install m i.lex.head.key entry names es vs env [] (body.eval m))
    [] (copies p es ++ names.filterMap fun b => if b.cleanup then some (b.site,.dispose) else none) false body.meaning.stops

def assignAt (m : Machine) (i : Input) (lhs rhs : List Child) : Meaning :=
  let es := lhs.flatMap Child.edges
  let run : Eval := fun env => .bind (Control.ordered (args lhs m env)) fun dest =>
    .bind (direct m env rhs) fun vs =>
      if vs.isEmpty && rhs.any (·.meaning.maySkip) then skip
      else if dest.length == es.length && vs.length == es.length then
        ((es.zip dest).zip ((rhs.flatMap Child.edges).zip vs)).foldr (fun ((t,d),(src,x)) rest =>
          if t.role == .blank then
            if (Raw.numberKind src.ty).isSome && x != m.blank then sequence (m.number.release x) rest else rest
          else
            let write := sequence (m.write i.site d x) rest
            if (Raw.numberKind t.ty).isSome then
              .bind (m.actions.read t.ty d) fun
                | [old] => sequence (m.number.release old) write
                | _ => Choice.bad
            else write) skip
      else Choice.bad
  join (lhs ++ rhs) run [] (copies i.site (rhs.flatMap Child.edges))

def writable (m : Machine) (e : Edge) (a : Authority) : Prop :=
  e.role = .blank ∨ (sliceValue m.types e.ty → a [.backing] = none)

end Production.Standard.General.Spec.Calculus
