import P3GeneralSpecExpressions
import P3GeneralGatherVisits

namespace Production.Standard.General.Spec.Calculus
open PartC Control Source Contexts
set_option autoImplicit false

-- A projected base in native array position keeps its address.
-- A slice base is loaded before the first bound is evaluated.
structure Indexed where
  input : Ground
  element : Ground
  subject : Dialect.Subject
  base : Need
  result : Ground
  role : Wiring.Role
  backing : Bool

structure Containers where
  -- Raw Odin indexability, including pointer, enum and map key types.
  index : Ground → Wiring.Role → Calls.Subscript → Option Indexed
  nativeIndex : Site → Indexed → Calls.Subscript → Value → List Value → Code
  keyTypes : Indexed → Calls.Subscript → List Ground → Prop
  elements : Ground → Value → Code
  allocate : Ground → List Value → Code
  replace : Ground → Value → List Value → Code
  range : Ground → Visits.RangeOps Value
  number : (k : Numeric) → Number k → Value

def readAt (m : Machine) (s : Scalars) (o : Containers) (i : Input) (h : Indexed)
    (rule : Dialect.Rule) (form : Calls.Subscript) (base : Value) (bounds : List Value) : Code :=
  if rule != .relative then o.nativeIndex i.site h form base bounds
  else match s.raw h.input base with
    | none => Choice.bad
    | some header =>
      match header.select form (bounds.map s.integer) with
      | none => s.invalid i.site
      | some segment => match form with
        | .range .. => values [s.view h.result segment]
        | .item =>
          let a := s.address h.element segment
          match h.role with
          | .place .. => values [a]
          | _ => m.actions.read h.element a

-- An unknown index can select any element, never just the first.
-- Preserve the original path on a known fixed interval. A projection
-- of a slice starts at its backing, not at the rebindable header.
noncomputable def anyItem (a : Authority) : Authority := by
  classical
  exact fun path =>
    if h : ∃ j, (a (.item j :: path)).isSome then a (.item h.choose :: path)
    else a path

def knownPosition (m : Machine) (c : CallsAt) (s : Scalars) (base : Ground)
    (rule : Dialect.Rule) (x : Child) : Option Nat := do
  let j ← knownInt c s x
  if j ≥ 0 then return j.toNat
  guard (rule == .relative)
  let .fixed n _ := underlying m.types base | none
  guard ((n : Int) + j ≥ 0)
  return ((n : Int) + j).toNat

noncomputable def projection (h : Indexed) (form : Calls.Subscript) (atIndex : Option Nat)
    (a : Authority) : Authority :=
  let parent := if h.backing then a.below [.backing] else a
  let item := fun j => match atIndex with
    | some off => parent.below [.item (off + j)]
    | none => anyItem parent
  match form with
  | .item => item 0
  | .range .. => fun
    | .backing :: .item j :: path => item j path
    | .backing :: path => parent path
    | _ => none

-- A set operator snapshots both tables after *all* operand effects.
-- In-place operators commit to the original table so every header
-- alias still sees it. A fresh result has a separate table.
def setAt (m : Machine) (o : Containers) (t : Ground) (act : Raw.Sets.Action)
    (vs : List Value) : Code :=
  let k : Table.Native.Keys Value := ⟨(m.domain t).test .eq,false⟩
  let bit := (m.domain bool).bit
  match act,vs with
  | .literal,items => o.allocate t (items.foldl (fun acc v => Table.Native.insert k v acc) [])
  | .equals neg,[x,y] => .bind (o.elements t x) fun xs => .bind (o.elements t y) fun ys =>
      values [bit (Table.Native.equal k xs ys != neg)]
  | .change remove,[place,v] => .bind (o.elements t place) fun xs =>
      o.replace t place ((if remove then Table.Native.remove else Table.Native.insert) k v xs)
  | .combine op inplace,[x,y] => .bind (o.elements t x) fun xs => .bind (o.elements t y) fun ys =>
      let items := Table.Native.apply k xs ys inplace op
      if inplace then o.replace t x items else o.allocate t items
  | _,_ => Choice.bad

def setShape (t : Ground) (count : Nat) :
    Raw.Sets.Action → Option (Grouping × List Ground × Bool)
  | .literal => some (dataAt (List.replicate count t),[.set t],true)
  | .equals _ => some (dataAt [.set t,.set t],[bool],false)
  | .combine _ false => some (dataAt [.set t,.set t],[.set t],true)
  | .change remove => some (⟨.each [.place true true,.value (some t)],2⟩,[],!remove)
  | .combine _ true => some (⟨.each [.place true true,.value (some (.set t))],2⟩,[],true)
  | .contains _ => none -- uses the needle-first membership rule

def loopTypes (d : Visits.Domain) (l : Visits.IndexLoop) :=
  (match l.element with
    | .omitted => []
    | .value => [d.elem]
    | .reference => [.pointer false d.elem]) ++ [l.index.identity]

def loopEdges (ts : List Ground) := ts.map fun t => Edge.mk t .value []

def frameAt (m : Machine) (i : Input) (bs : List Binder) (ts : List Ground)
    (rights : List Authority) (env : Lex) (loopBody : Bool) :=
  let base := if loopBody then i.lex.iterate i.site else {i.lex.operand.enter with inGather := true}
  ∃ after, bindAll m.types .initializer i.lex.head.key i.here.position.length
    base.locals bs (loopEdges ts) rights = some after ∧ env = {base with locals := after}

def rangeAt (m : Machine) (o : Containers) (i : Input) (l : Visits.IndexLoop)
    (bs : List Binder) (d : Visits.Domain) (t : Ground) (input body : Child) : Meaning :=
  join [input,body] fun e =>
    Visits.traversal (o.range t) d l (input.eval m e) fun index row n =>
      install m i.lex.head.key n bs (loopEdges (loopTypes d l))
        (row ++ [o.number l.index index]) e [] (body.eval m)

-- Gather.iteration supplies the individual live fetches. The filter
-- and kept row receive the same activation. Rejecting a row never
-- evaluates a key, value or spread.
structure Stream where
  source : Ground
  fields : List Ground
  access : Authority → List Authority
  fetch : Value → List Code

def enterRow (m : Machine) (i : Input) (bs : List Binder) (ts : List Ground)
    (e : Env) (fetch : Code) : Code :=
  declare fetch fun vs n =>
    install m i.lex.head.key n bs (loopEdges ts) vs e [] fun fresh =>
      values ((fresh.take (fresh.length - e.length)).map Prod.snd)

def rowEnv (i : Input) (bs : List Binder) (addresses : List Value) (e : Env) : Env :=
  let keys := bs.filterMap fun b =>
    if b.name == "_" then none else some (slot (b.site,i.lex.head.key.2) false 0)
  keys.reverse.zip addresses ++ e

structure Builder where
  input : Stream
  cols : Gather.Columns
  dst : Gather.Target cols
  view : Gather.View Value dst
  empty : Value
  storage : Iteration.Builder Value

def columns : Gather.Columns → List Ground
  | .single t => [t.source]
  | .pair k v => [k.source,v.source]

def spreadSource : {cs : Gather.Columns} → Gather.Origin cs → Ground
  | .single t,.array n => .fixed n t.source
  | .single t,.slice => .slice t.source
  | .single t,.dynamic => .dynamic t.source
  | .single t,.inlineDynamic cap => Sequence.Fold.bounded cap t.source
  | .single t,.set => .set t.source
  | .pair k v,.map => .map k.source v.source

def Builder.produced (b : Builder) :=
  match b.view.source with
  | none => columns b.cols
  | some src => [spreadSource src]

def staticSize (t : Ground) :=
  match t with
  | .fixed n _ => some n
  | _ => none

def rowsAt (m : Machine) (i : Input) (b : Builder) (bs : List Binder)
    (guarded : Option Child) (ys : List Child) (env : Env) (vs : List Value) :=
  vs.flatMap fun v => (b.input.fetch v).map fun get =>
    Iteration.Row.mk (enterRow m i bs b.input.fields env get)
      (fun addrs => guarded.map (fun g => g.eval m (rowEnv i bs addrs env)))
      (fun addrs => Control.ordered (args ys m (rowEnv i bs addrs env)))

-- A normal native construction must exhibit the actual accepted
-- contributions in visit order. Its size is computed *after* filtering
-- and flattening. Failed inserts still use Iteration.checked.
def built (m : Machine) (c : CallsAt) (i : Input) (b : Builder) (bs : List Binder)
    (x : Child) (guarded : Option Child) (ys : List Child) (dst : Ground) :=
  let p := c.phase.context.project
  let extent := staticSize dst
  Gather.output (extent.getD 0) b.dst = dst ∧
  (∀ src, b.view.source = some src → Gather.accepts b.dst src) ∧
  b.storage.test = (m.domain bool).read ∧
  (∀ env h n vs g j es,
    Runs p (x.eval m env) h n es (.normal vs) g j →
    let rows := rowsAt m i b bs guarded ys env vs
    Gather.Holds b.view.repr b.dst g b.empty [] ∧
    ∀ out more k l, Runs p (Iteration.build b.storage i.site rows b.empty) g j more (.normal out) k l →
      ∃ result final, out = [result] ∧
        Gather.Visits p b.storage b.view rows g j b.empty [] more result final k l ∧
        ∀ size, extent = some size → final.length = size)

-- The outer handle is new. Shallow copies still carry any restrictions
-- of the copied elements. A spread reads one level of its input.
def inlineSource : {cs : Gather.Columns} → Gather.Origin cs → Bool
  | _,.array _ | _,.inlineDynamic _ => true
  | _,_ => false

noncomputable def gatheredRights (b : Builder) (ys : List Child) : Authority :=
  let rights := (ys.flatMap (·.meaning.access)).foldr addRights clear
  let a := match b.view.source with
    | none => rights
    | some src => anyItem (if inlineSource src then rights else rights.below [.backing])
  fun
    | .backing :: .item _ :: path | .item _ :: path => a.copy path
    | _ => none

noncomputable def buildAt (m : Machine) (i : Input) (b : Builder) (bs : List Binder) (x : Child)
    (guarded : Option Child) (ys : List Child) : Meaning :=
  let run := fun env => Gather.construction b.storage i.site (x.eval m env)
    (rowsAt m i b bs guarded ys env) b.empty
  join ([x] ++ guarded.toList ++ ys) run [gatheredRights b ys] [(i.site,.allocate)]

def constContext (w : Expected) :=
  match w.positions with
  | [⟨.value _ true,_⟩] => true
  | _ => false

def streamUse (m : Machine) (t : Ground) (x : Child) : Need :=
  match underlying m.types t,x.raw with
  | .fixed ..,[.typed _ (.place true _)] => .place true false
  | _,_ => .value (some t)

inductive CollectionForm where
  | index (form : Calls.Subscript)
  | set (t : Ground) (op : Raw.Sets.Action)
  | each (l : Visits.IndexLoop) (bs : List Binder)
  | gather (target : Ground) (bs : List Binder) (spread guarded : Bool)

inductive CollectionAt (m : Machine) (c : CallsAt) (s : Scalars) (o : Containers) (cmd : Argv.Command)
    (builders : Occurrence → Option Builder) : Clause CollectionForm where
  | index {i : Input} (x : Child) (xs : List Child) (t : Ground) (role : Wiring.Role)
      (a : Authority) (form : Calls.Subscript) (h : Indexed) (rule : Dialect.Rule) (ts : List Ground) :
      x.raw = [.typed t role] → x.meaning.access = [a] → o.index t role form = some h →
      i.here.rule = .bounds h.subject → Mixed.route cmd i.here = some (.subscript h.subject rule) →
      i.groups = [⟨.each [h.base],1⟩,dataAt ts] → operands i (x::xs) →
      ts.length = form.arity → o.keyTypes h form ts →
      CollectionAt m c s o cmd builders (.index form) i (x::xs) [.typed h.result h.role]
        {join (x::xs) (fun e => .bind (x.eval m e) fun
          | [v] => .bind (Control.ordered (args xs m e)) (readAt m s o i h rule form v)
          | _ => Choice.bad) [projection h form
            (match form with
             | .range false _ => some 0
             | _ => xs.head?.bind (knownPosition m c s t rule)) a] with source := .load false false}
  | set {i : Input} (t : Ground) (act : Raw.Sets.Action) (xs : List Child)
      (g : Grouping) (ts : List Ground) (alloc : Bool) :
      i.here.rule = .extension "collection-set" → s.keyAllowed t → operands i xs →
      setShape t xs.length act = some (g,ts,alloc) → i.groups = [g] →
      (ts = [] → (xs.head?.map Child.results) = some [.set t]) →
      CollectionAt m c s o cmd builders (.set t act) i xs (ordinary ts)
        (join xs (fun e => .bind (Control.ordered (args xs m e)) (setAt m o t act))
          (List.replicate ts.length clear) (if alloc then [(i.site,.allocate)] else []))
  | each {i : Input} (l : Visits.IndexLoop) (bs : List Binder) (x body : Child)
      (t : Ground) (role : Wiring.Role) (a : Authority) (d : Visits.Domain) (need : Need) :
      i.here.rule = .extension "loop-typed" → i.site = l.label → x.frame = i.lex.operand →
      x.raw = [.typed t role] → x.meaning.access = [a] →
      Visits.admitted m.types l t role a d →
      need = (if (d.base == .inlinePlace || d.base == .currentBacking) && (role matches .place true _)
        then .place true false else .value (some t)) →
      i.groups = [⟨.each [need],1⟩,stmts 1] →
      frameAt m i bs (loopTypes d l)
        (if l.element == .omitted then [clear] else [a.copy,clear]) body.frame true →
      CollectionAt m c s o cmd builders (.each l bs) i [x,body] [] (rangeAt m o i l bs d t x body)
  | gather {i : Input} (bs : List Binder) (x : Child) (guarded : Option Child)
      (ys : List Child) (t dst : Ground) (a : Authority) (b : Builder) (spread : Bool) (f : Lex) :
      i.here.rule = .extension "collection-build" → builders i.here = some b →
      i.lex.inGather = false → x.frame = {i.lex.operand with inGather := true} →
      b.input.source = t → x.meaning.access = [a] → spread = b.view.source.isSome →
      (staticSize dst).isSome = constContext i.want →
      built m c i b bs x guarded ys dst →
      i.groups = [⟨.each [streamUse m t x],1⟩,dataAt (guarded.toList.map fun _ => bool),dataAt b.produced] →
      frameAt m i bs b.input.fields (b.input.access a) f false →
      (∀ x ∈ guarded.toList ++ ys, x.frame = f) →
      CollectionAt m c s o cmd builders (.gather dst bs spread guarded.isSome) i
        ([x] ++ guarded.toList ++ ys) [.typed dst (if constContext i.want then .constant else .value)]
          (buildAt m i b bs x guarded ys)

end Production.Standard.General.Spec.Calculus
