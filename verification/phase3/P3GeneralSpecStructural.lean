import P3GeneralSpecKernel

namespace Production.Standard.General.Spec.Calculus
open PartC Control Source Contexts
set_option autoImplicit false

-- There is no implicit continuation outside a block. The abstract
-- syntax places the rest of the current block below each binder or
-- defer. A following sibling cannot see a binder introduced in a block.
inductive Structural where
  | literal (token : Literal)
  | typeOf (ty : Ground)
  | discard (ty : Ground)
  | name (spelling : String)
  | parens
  | empty
  | block
  | thenDo
  | bind (names : List Binder)
  | assign (count : Nat)
  | delay
  | test
  | ternary (t : Ground)
  | logic (conjunction : Bool)
  | loop
  | forever
  | jump (again : Bool) (label : Site)
  | exit (how : End)
  | panic (message : String)

def address (h : Linking.Head Ground) (e : Env) (r : Result Ground) :=
  r.binder.bind fun b => Resolved.read e (b.2,h.key.2)

def save (m : Machine) (i : Input) (e : Env) (xs : List Value) : Code :=
  let h := i.lex.head
  (h.outputs.zip xs).foldr (fun (r,x) tail =>
    if r.binder.isNone then tail else match address h e r with
    | some a => sequence (m.write i.site a x) tail
    | none => Choice.bad) skip

def reload (m : Machine) (i : Input) (e : Env) (r : Result Ground) : Code :=
  match address i.lex.head e r with
  | some a => m.actions.read r.type a
  | none => if r.binder.isSome then Choice.bad else values [m.zero r.type]

def terminal (m : Machine) (i : Input) (how : End) (xs : List Child) :=
  let run : Eval := fun env =>
    if how == .bare then bare i.site (Control.ordered (i.lex.head.outputs.map (reload m i env)))
    else capture i.site (some (save m i env)) [direct m env xs]
  join xs run [] (copies i.site (xs.flatMap Child.edges)) false true

def Lex.iterate (f : Lex) (site : Site) : Lex :=
  { f.operand.enter with breaks := site::f.breaks, continues := site::f.continues, nextArm := none }

-- The outer procedure block introduces locals, but retains the fn
-- tail context. Ordinary nested statement blocks remove that context.
def Lex.compound (f : Lex) (position : List Nat) : Lex :=
  if position.isEmpty then f.enter else f.operand.enter

def bindingRule (names : List Binder) : Rule :=
  if names.any Binder.cleanup then .extension "scope-owner"
  else if names.any Binder.fixed then .extension "binding-immutable"
  else .inheritOdin .declaration

def addRights (a b : Authority) : Authority := fun r => (a r).orElse fun _ => b r
def alternatives (n : Nat) (ys : List Child) : List Authority :=
  ys.foldr (fun y acc => y.meaning.access.zipWith addRights acc) (List.replicate n clear)

-- Supply and operation are conclusions. In particular, parentheses
-- forward the *raw* child. The inherited demand is discharged once,
-- at the outer port, even if it materializes an untyped literal.
inductive StructureAt (m : Machine) : Clause Structural where
  | literal {i : Input} (x) :
      i.here.rule = .inheritOdin .operation → i.groups = [] →
      StructureAt m (.literal x) i [] [.untyped x] (join [] (fun _ => skip) [clear])
  | ty {i : Input} (t) :
      i.here.rule = .inheritOdin .representation → i.groups = [] →
      StructureAt m (.typeOf t) i [] [.typed t .typeArg] (join [] (fun _ => skip) [clear])
  | discard {i : Input} (t) :
      i.here.rule = .inheritOdin .lookup → i.groups = [] →
      StructureAt m (.discard t) i [] [.typed t .blank] (join [] (fun _ => values [m.blank]) [clear])
  | name {i : Input} {x : Local} (s : String) :
      i.here.rule = .inheritOdin .lookup → i.groups = [] → nearest i.lex.locals s = some x →
      i.lex.constants x.slot.declared = none →
      StructureAt m (.name s) i [] [x.offers]
        {(join [] (fun e => match Resolved.read e x.slot.declared with
          | some a => values [a]
          | none => Choice.bad) [x.access]) with
          source := .load false (i.lex.head.outputs.any fun r =>
            r.binder.any fun b => b.2 == x.slot.declared.1)}
  | constant {i : Input} {x : Local} (s : String) (v : Value) :
      i.here.rule = .inheritOdin .lookup → i.groups = [] → nearest i.lex.locals s = some x →
      i.lex.constants x.slot.declared = some (x.ty,v) →
      StructureAt m (.name s) i [] [.typed x.ty .constant] (join [] (fun _ => values [v]) [clear])
  | parens {i : Input} (x : Child) :
      i.here.rule = .inheritOdin .operation → i.groups = [⟨.parentheses,1⟩] →
      x.frame = i.lex.operand →
      StructureAt m .parens i [x] x.raw x.meaning
  | empty {i : Input} :
      i.here.rule = .extension "eval-order" → i.groups = [] →
      StructureAt m .empty i [] [] (join [] fun _ => skip)
  | block {i : Input} (x : Child) :
      i.here.rule = .extension "eval-order" → i.groups = [stmts 1] →
      x.frame = i.lex.compound i.here.position →
      StructureAt m .block i [x] [] x.meaning
  | thenDo {i : Input} (x y : Child) :
      i.here.rule = .extension "eval-order" → i.groups = [stmts 2] →
      x.frame = i.lex.operand → y.frame = i.lex →
      StructureAt m .thenDo i [x,y] [] (join [x,y] (fun e => sequence (x.eval m e) (y.eval m e))
        [] [] false (x.meaning.stops || y.meaning.stops))
  | bind {i : Input} (bs : List Binder) (xs : List Child) (y : Child) {after : Locals} :
      i.here.rule = bindingRule bs →
      i.groups = [⟨.initialize bs,xs.length⟩,stmts 1] → operands i xs →
      declaration m.types .block i.lex.head.key i.here.position.length i.lex.locals bs
        (xs.map Child.payload) (xs.map Child.edges) after →
      y.frame = { i.lex with locals := after } →
      StructureAt m (.bind bs) i (xs ++ [y]) [] (declareAt m i bs xs y)
  | assign {i : Input} (xs ys : List Child) :
      i.here.rule = .extension "emit-assignment" →
      i.groups = [⟨.assigning xs.length,xs.length + ys.length⟩] → operands i (xs ++ ys) →
      (∀ a ∈ (xs.flatMap Child.edges).zip (ys.flatMap (·.meaning.access)), writable m a.1 a.2) →
      StructureAt m (.assign xs.length) i (xs ++ ys) [] (assignAt m i xs ys)
  | delay {i : Input} (cleanup rest : Child) :
      i.here.rule = .extension "eval-defer" → i.groups = [stmts 2] →
      cleanup.frame = i.lex.delay → rest.frame = i.lex →
      StructureAt m .delay i [cleanup,rest] [] (join [cleanup,rest]
        (fun e => .ensure (rest.eval m e) fun _ => cleanup.eval m e)
        [] [] false rest.meaning.stops)
  | test {i : Input} (x y z : Child) :
      i.here.rule = .extension "eval-choice" → i.groups = [dataAt [bool],stmts 2] →
      x.frame = i.lex.operand → y.frame = i.lex.operand.enter → z.frame = i.lex.operand.enter →
      StructureAt m .test i [x,y,z] [] (join [x,y,z]
        (fun e => branch (m.domain bool).read (x.eval m e) (y.eval m e) (z.eval m e))
        [] [] false (y.meaning.stops && z.meaning.stops))
  | ternary {i : Input} (x y z : Child) (t : Ground) :
      i.here.rule = .extension "expr-ternary" → i.groups = [dataAt [bool,t,t]] →
      operands i [x,y,z] → armContext m.types i.want [.yields [y.raw],.yields [z.raw]] [t] →
      StructureAt m (.ternary t) i [x,y,z] (ordinary [t]) (join [x,y,z]
        (fun e => branch (m.domain bool).read (x.eval m e) (direct m e [y]) (direct m e [z]))
        (alternatives 1 [y,z]))
  | logic {i : Input} (x y : Child) (both) :
      i.here.rule = .extension "eval-choice" → i.groups = [dataAt [bool,bool]] →
      operands i [x,y] →
      StructureAt m (.logic both) i [x,y] (ordinary [bool]) (join [x,y]
        (fun e => Choice.logic (m.domain bool) both (x.eval m e) (y.eval m e)) [clear])
  | loop {i : Input} (x y z : Child) :
      i.here.rule = .extension "eval-choice" → i.groups = [dataAt [bool],stmts 2] →
      x.frame = i.lex.operand → y.frame = i.lex.iterate i.site → z.frame = i.lex.operand →
      StructureAt m .loop i [x,y,z] [] (join [x,y,z]
        fun e => whileDo i.site (m.domain bool).read (x.eval m e) (y.eval m e) (z.eval m e))
  | forever {i : Input} (body : Child) :
      i.here.rule = .extension "eval-choice" → i.groups = [stmts 1] →
      body.frame = i.lex.iterate i.site →
      StructureAt m .forever i [body] [] (join [body]
        (fun e => .loop i.site (body.eval m e) skip)
        [] [] false (!body.meaning.leaves.contains i.site))
  | jump {i : Input} (again : Bool) (label : Site) :
      i.here.rule = .extension "eval-exit" → i.groups = [] →
      label ∈ (if again then i.lex.continues else i.lex.breaks) →
      StructureAt m (.jump again label) i [] [] {join []
        (fun _ => .finish (if again then .again i.site label else .leave i.site label)) [] [] false true with
          leaves := if again then [] else [label]}
  | exit {i : Input} (how : End) (xs : List Child) :
      i.here.rule = (if how == .expression then .extension "fn-tail" else .extension "eval-exit") →
      i.groups = [⟨.returning i.lex.head i.lex.inDefer how,xs.length⟩] → operands i xs →
      (how = .expression → i.lex.tail ∧ xs.length = 1) →
      ((how = .bare ∧ delivery i.lex.head i.lex.inDefer how = some .reload ∧ xs = []) ∨
       returned m.types i.lex.head i.lex.inDefer how (xs.map Child.raw) (xs.map Child.edges)) →
      StructureAt m (.exit how) i xs [] (terminal m i how xs)
  | panic {i : Input} (message : String) :
      i.here.rule = .extension "eval-trap" → i.groups = [] →
      StructureAt m (.panic message) i [] [] (join []
        (fun _ => trap i.site message) [] [(i.site,.fatal)] false true)

end Production.Standard.General.Spec.Calculus
