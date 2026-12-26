import P3Instances
import P3Work

/- Required work is indexed by the enclosing concrete specialization
   and the original use, never by the textual name of the callee.
   Revisit dependent calls after each result. A result cannot be read
   from an overlaid file or from a different specialization. -/
namespace Production.Standard.Stage
open PartC Calls
set_option autoImplicit false

abbrev Id := String × Site
abbrev Values := List (Id × Datum)

structure Request where
  id : Id
  ty : Ty
  body : List Step

-- Literal values and completed directives can decide a guard. Runtime
-- bindings are deliberately unknown, even if the last write was a literal.
abbrev Stack := List (Option Datum)
def truth : Stack → Option Bool
  | some (.flag v)::_ => some v
  | _ => none

def combine (k : Calls.Op) (stack : Stack) : Stack :=
  match stack with
  | some b::some a::rest => applyOp k a b :: rest
  | _ => none::stack.drop 2

def build (s : Shape) (fields : List Field) (stack : Stack) : Stack :=
  let known := do
    let args ← (stack.take fields.length).reverse.mapM id
    buildRecord s fields args
  known :: stack.drop fields.length

def projectValue (f : Field) : Stack → Stack
  | some (.record v)::rest => Calls.project v f :: rest
  | stack => none::stack.drop 1

def intervalValue (closed : Bool) : Stack → Stack
  | some (.number hi) :: some (.number lo) :: some (.number x) :: vs =>
    some (.flag (Decision.truth closed x lo hi)) :: vs
  | st => none :: st.drop 3

-- No operand can become a known fact at a join unless both possible
-- paths agree. Saved destinations below a selector survive the join.
def joinStack (a b : Stack) : Stack :=
  if a.length == b.length then a.zipWith (fun x y => if x == y then x else none) b else []

def chosen (test : Option Bool) (a b : Stack) := match test with
  | some true => a
  | some false => b
  | none => joinStack a b

def abstractStep (st : Stack) : Step → Stack
  | .push v => some v :: st
  | .read .. => none::st
  | .negate => (truth st).map (Datum.flag ∘ (!·)) :: st.drop 1
  | .reduce op count _ =>
    ((st.take count).reverse.mapM id >>= reduceValues op) :: st.drop count
  | .arithmetic _ op shape _ =>
    let value := do
      let some b::some a::_ := st | none
      calculate op shape a b
    value :: st.drop 2
  | .binary op => combine op st
  | .duplicate => st.head?.join :: st
  | .interval closed => intervalValue closed st
  | .construct shape fields => build shape fields st
  | .project field => projectValue field st
  | .indirect _ a _ =>
    let rest := st.drop (a.inputs.length+1)
    if a.result.isSome then none::rest else rest
  | .call _ _ arity => none::st.drop arity
  | .generic _ _ args => none::st.drop args.length
  | .unpack count => List.replicate count none ++ st.drop 1
  | .abort .. | .finishSwitch _ | .openFields .. => st
  | .arrange ps => (Calls.Parallel.arrange ps st).getD []
  | .patch .. | .discard | .bind .. => st.drop 1
  | .barrier .. => st
  | .pick _ form _ => none :: st.drop (form.arity + 1)
  | .gather _ op => if op.result then none :: st.drop op.arity else st.drop op.arity
  | .series _ op => none :: st.drop op.arity
  | .format op => none :: st.drop op.arity
  | .measure | .view _ | .load _ => none :: st.drop 1
  | _ => []

structure Pass where
  rev : List Step := []
  stack : Stack := []
  first : Option Request := none

def Pass.code (s : Pass) := s.rev.reverse

def Pass.emit (s : Pass) (k : Step) (st : Stack) (request : Option Request := none) : Pass :=
  ⟨k::s.rev,st,s.first <|> request⟩

-- Short-circuit facts apply to the result, without erasing evaluation
-- of the left operand. An unknown guard admits both outcomes.
def shortResult (skip : Bool) (left right : Option Bool) : Option Bool :=
  if left == some skip || right == some skip then some skip
  else if left.isSome then right else none

mutual
  def visit (key : String) (done : Values) (s : Pass) : Step → Pass
    | .required p ty retain body =>
      match done.lookup (key,p) with
      | some value =>
        -- A condition query supplies a fact for abstract evaluation.
        -- Runtime still executes the residual expression in place.
        let residual := if retain then (scan key done {} body).rev else [.push value]
        {s with rev := residual ++ s.rev,stack := some value :: s.stack}
      | none =>
        let arg := scan key done {} body
        let req := Request.mk (key,p) ty arg.code
        s.emit (.required p ty retain arg.code) (none :: s.stack) (arg.first <|> some req)
    | .short skip rhs =>
      let left := truth s.stack
      let right := if left == some skip then {} else scan key done {stack := s.stack.drop 1} rhs
      let result := shortResult skip left (truth right.stack)
      s.emit (.short skip right.code) (result.map Datum.flag :: s.stack.drop 1) right.first
    | .branch p yes no =>
      let test := truth s.stack
      let entry : Pass := {stack := s.stack.drop 1}
      let a := if test == some false then {} else scan key done entry yes
      let b := if test == some true then {} else scan key done entry no
      s.emit (.branch p a.code b.code) (chosen test a.stack b.stack) (a.first <|> b.first)
    | .loop p condition body =>
      let test := scan key done {} condition
      let iter := if truth test.stack == some false then {} else scan key done {} body
      s.emit (.loop p test.code iter.code) s.stack (test.first <|> iter.first)
    | k => s.emit k (abstractStep s.stack k)
  def scan (key : String) (done : Values) (s : Pass) : List Step → Pass
    | [] => s
    | k::tail => scan key done (visit key done s k) tail
end

-- The first outstanding request in a function takes precedence over
-- requests in guards and bodies that it could later render inactive.
def prepare (fs : Calls.Package) (done : Values) : Calls.Package × List Request :=
  let rows := fs.map fun (key,f) =>
    let s := scan key done {} f.code
    ((key,{f with code := s.code}),s.first)
  (rows.map Prod.fst, rows.filterMap Prod.snd)

-- A structural enumeration, independent of reachability. This list
-- supplies a decreasing set of keys, never an execution timeout.
mutual
  def atStep : Step → List (Site × List Step)
    | .required p _ _ body => (p,body) :: sites body
    | .short _ rest => sites rest
    | .branch _ a b | .loop _ a b | .again _ a b => sites a ++ sites b
    | _ => []
  def sites : List Step → List (Site × List Step)
    | [] => []
    | k::ks => atStep k ++ sites ks
end

def locations (fs : Calls.Package) : List Id :=
  fs.flatMap fun (key,f) => (sites f.code).map (fun x => (key,x.1))

structure Effects where
  dependencies : List String := []
  stopped : Option Cause := none
  pending : Bool := false
  hasStorage : Bool := false

def Effects.join (a b : Effects) : Effects :=
  ⟨a.dependencies ++ b.dependencies,a.stopped <|> b.stopped,
    a.pending || b.pending,a.hasStorage || b.hasStorage⟩

mutual
  def effects (operand : Bool) : Step → Effects
    -- The invalid operand is the runtime read. The binding itself is legal.
    | .read p _ =>
      if operand then {stopped := some ⟨"comptime","runtime-input",p,[]⟩} else {}
    | .candidate _ _ _ _ code => inspectCode operand code
    | .retained p _ | .barrier p => {stopped := some ⟨"comptime","runtime-barrier",p,[]⟩}
    | .showInt p => {stopped := some ⟨"comptime","host-io",p,[]⟩}
    | .push (.pointer (some target)) => {dependencies := [target.key]}
    | .indirect _ a _ => {hasStorage := a.inputs.contains .slice || a.result == some .slice}
    | .call _ key _ => {dependencies := [key]}
    | .generic _ key args => {dependencies := [instanceKey key args]}
    | .short _ rhs => inspectCode operand rhs
    | .branch _ a b | .loop _ a b | .again _ a b =>
      (inspectCode operand a).join (inspectCode operand b)
    | .required _ _ _ body => {(inspectCode true body) with pending := true}
    | .format (.literal _) => {}
    | .gather .. | .series .. | .scan .. | .format .. | .create .. | .pick .. | .measure | .free .. | .store _ | .view _ | .load _ => {hasStorage := true}
    | .push _ | .negate | .binary _ | .arithmetic .. | .reduce .. | .duplicate | .interval _ | .construct .. | .project _ | .bind .. | .unpack _ | .abort .. | .finishSwitch _ | .openFields .. | .arrange _ | .patch .. | .discard | .leave _ | .start _ => {}
  def inspectCode (operand : Bool) : List Step → Effects
    | [] => {}
    | k::ks => (effects operand k).join (inspectCode operand ks)
end

-- Each round removes at least one definition. Back edges to the same
-- concrete instance do not ask for another copy of its effect summary.
def expand : Nat → List (String × Effects) → Effects → Effects
  | 0,_,e => e
  | n+1,rest,e =>
    let (hits,others) := rest.partition fun row => e.dependencies.contains row.1
    if hits.isEmpty then e else
      expand n others (hits.foldl (fun acc p => acc.join p.2) e)

def analyze (fs : Calls.Package) (r : Request) : Effects :=
  let table := fs.map fun (key,f) => (key,inspectCode false f.code)
  expand table.length table (inspectCode true r.body)

-- No heap-using helper is assigned a scalar-only materialization rule.
-- Defer those inputs to the broader scratch/ownership semantics.
def admitted (fs : Calls.Package) : Bool :=
  if (locations fs).isEmpty then true else
    let table := fs.map fun (key,f) => (key,inspectCode false f.code)
    decide (locations fs).Nodup && fs.all fun (_,f) =>
      (sites f.code).all fun (_,body) =>
        !(expand table.length table (inspectCode true body)).hasStorage

end Production.Standard.Stage
