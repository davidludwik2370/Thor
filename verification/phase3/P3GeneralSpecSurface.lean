import P3GeneralSpecCollections
import P3GeneralFormatDelivery
import P3GeneralUsing
import P3GeneralNameRules

namespace Production.Standard.General.Spec.Calculus
open PartC Control Source Contexts Sequence.Fold
set_option autoImplicit false

-- The inherited case is an ordinary strict Odin primitive at one
-- selected signature. It never sees unevaluated operands, the meaning
-- of a block, or a dispatch table indexed by Thor rules.
structure Primitive where
  needs : List Need
  results : List Supply
  effects : List Effects.Step
  permission : List Authority → List Authority
  apply : Site → List Value → Code

-- A compound update captures the writable place once. A strict operand
-- can change that place before the read. Boolean updates instead read
-- first and may skip the entire right side. Exact numbers snapshot the
-- old mathematical value and retire the current owner at commitment.
namespace Update

def operator (token : String) : Option String := do
  guard (["+=", "-=", "*=", "/=", "%=", "%%=", "&=", "|=", "~=", "&~=",
    "<<=", ">>=", "||=", "&&=", "**="].contains token)
  return (token.dropEnd 1).toString

def one {α : Type} (term : Term α) (next : α → Term α) : Term α :=
  .bind term fun
    | [x] => next x
    | _ => Choice.bad

def strict {α : Type} (dst rhs : Term α) (load : α → Term α)
    (operate store : α → α → Term α) :=
  one dst fun d => one rhs fun y => one (load d) fun x => one (operate x y) (store d)

def lazyBool {α : Type} (dst rhs : Term α) (load : α → Term α)
    (test : List α → Bool) (both : Bool) (store : α → α → Term α) :=
  one dst fun d => one (load d) fun x =>
    if test [x] == both then one rhs (store d) else skip

def big (m : Machine) (i : Input) (t : Ground) (dst rhs : Code)
    (op : List Value → Code) :=
  one dst fun d => one (m.actions.read t d) fun old =>
    NumericCopy.observing m.number t .read old fun saved =>
      one rhs fun y => .ensure
        (one (op [saved,y]) fun result =>
          one (m.actions.read t d) fun current =>
            sequence (m.number.release current) (m.write i.site d result))
        (fun _ => m.number.release y)

abbrev NativeOps := String → List Supply → Option Primitive

-- Operator selection uses the loaded left type. Keep native shift
-- counts and other heterogeneous right operands at the selected type.
inductive Selected (m : Machine) (c : CallsAt) (s : Scalars) (odin : NativeOps)
    (i : Input) (sym : String) (t : Ground) (y : Child) (raw : Supply) :
    Need → (Code → Env → Code) → Effects.Trace → Prop where
  | native (op : Primitive) (need : Need) :
      Operators.select m.types sym (some t) (.typed t .value) raw = .native →
      sym ≠ "&&" → sym ≠ "||" →
      odin ("binary:" ++ sym) [.typed t .value,raw] = some op →
      op.needs = [.value (some t),need] → op.results = ordinary [t] →
      (∃ hint, need = .value hint false) →
      Selected m c s odin i sym t y raw need
        (fun dst e => strict dst (y.eval m e) (m.actions.read t)
          (fun a b => op.apply i.site [a,b]) (m.write i.site))
        (op.effects.map fun effect => (i.site,effect))
  | logical (both : Bool) :
      sym = (if both then "&&" else "||") → underlying m.types t = bool →
      Selected m c s odin i sym t y raw (.value (some t))
        (fun dst e => lazyBool dst (y.eval m e) (m.actions.read t)
          (m.domain t).read both (m.write i.site)) []
  | power (r : Edge) :
      sym = "**" → y.edges = [r] →
      Operators.power m.types s.facts (some t) (.typed t .value) raw (knownInt c s y)
        t ⟨t,.value,[]⟩ r →
      Selected m c s odin i sym t y raw (.value (some t))
        (fun dst e => strict dst (y.eval m e) (m.actions.read t)
          (powerAt m s i.site t) (m.write i.site)) []
  | record (layout : Operators.Layout) :
      Operators.fieldwise m.types s.facts sym t [.typed t .value,raw]
        (⟨t,.value,[]⟩ :: y.edges) layout →
      Selected m c s odin i sym t y raw (.value (some t))
        (fun dst e => strict dst (y.eval m e) (m.actions.read t)
          (fun a b => Operators.expand layout s.fields s.build (binaryAt m s i.site sym)
            (values [a]) (values [b])) (m.write i.site)) []
  | exact (r : Edge) (op : Raw.ScalarOp.OperationAt) :
      y.edges = [r] → op.output = t →
      Operators.logical m.types i.site sym (some t) (.typed t .value) raw t ⟨t,.value,[]⟩ r op →
      Selected m c s odin i sym t y raw (.value (some t))
        (fun dst e => big m i t dst (direct m e [y]) (s.exact op))
        [(i.site,.allocate),(i.site,.dispose)]

end Update

structure NamesAt where
  project : Catalog.Project
  answers : Catalog.Answers
  declarations : Site → NameRules.Declaration
  environment : Origin.Environment
  cursor : Occurrence → NameRules.Use
  promoted : Occurrence → Lexical Names.Using.Target
  select : Names.Using.Step → Ground → Option Ground
  projectField : Names.Using.Step → Value → Code
  location : Site → Value
  locationType : Ground

def resolves (n : NamesAt) (i : Input) (a : Phases.Call) :=
  match a.selection.target with
  | .named env _ d _ _ => env = n.environment ∧
      NameRules.named n.project n.answers n.environment i.site (n.cursor i.here)
        (some a.selection.target) d
  | .direct k => ∃ x, nearest i.lex.locals (n.cursor i.here).root = some x ∧ x.slot.declared = k

def pathType (n : NamesAt) (t : Ground) (path : Names.Using.Path) :=
  path.foldlM (fun u next => n.select next u) t

def fieldRights (a : Authority) (path : Names.Using.Path) :=
  path.foldl (fun acc step =>
    let root := if step.indirect then clear else acc
    match step.member with
    | .inl k => root.below [.field k]
    | .inr j => root.below [.item j]) a

def fieldAtUse (n : NamesAt) (k : Callee) (path : Names.Using.Path) (e : Env) : Code :=
  match Resolved.read e k with
  | none => Choice.bad
  | some a => path.foldl (fun prev step => Term.bind prev fun
      | [v] => n.projectField step v
      | _ => Choice.bad) (values [a])

-- The installed library has its own declarations. A source body is
-- always an ordinary selected application, including map, clone and
-- worker code. A same-spelled local cannot acquire a library summary.
inductive Service where
  | map | parallel | sort | zip | reduce | arena | clone | digest | format

def Service.rule : Service → Rule
  | .map => .extension "basic-map"
  | .parallel => .extension "basic-pmap"
  | .sort => .extension "basic-sort"
  | .zip => .extension "basic-zip"
  | .reduce => .extension "basic-reduce"
  | .arena => .extension "basic-arena"
  | .clone => .extension "basic-clone"
  | .digest => .extension "basic-hash"
  | .format => .extension "format-helpers"

structure Installed where
  forms : Callee → Option Wiring.Form
  catalogue : Origin.Vocabulary Service
  sorting : Origin.Vocabulary Sorted.Installed
  sorter : Sorted.NativeSort Value

def serviceAt (n : NamesAt) (b : Installed) (i : Input) (kind : Service) (k : Callee) :=
  ∃ name decl, NameRules.locate n.project n.answers i.site (n.cursor i.here) = some name ∧
    Origin.Denotes n.environment name (.original decl) ∧
    ∃ path pkg, Origin.classify n.environment (.original decl) = some (.installed path pkg decl) ∧
      b.catalogue.environment = n.environment ∧
      b.catalogue.primitive (.installed path pkg decl) k = some kind ∧
      Services.Library.selects b.forms b.catalogue name k (.inl k)

inductive Piece (α : Type) where
  | bytes (span : List UInt8)
  | field (spec : Interpolation.Spec) (ty : Ground) (arg : α) (width : Option α)

def Piece.shape : Piece Child → Piece Unit
  | .bytes bs => .bytes bs
  | .field spec t _ w => .field spec t () (w.map fun _ => ())

def Piece.children : Piece Child → List Child
  | .bytes _ => []
  | .field _ _ x w => x :: w.toList

-- Native formatting operates on the selected verb and the saved value.
-- The destination is local to one interpolation, including nested holes.
structure Text where
  reserve : Code
  bytes : Value → List UInt8 → Code
  width : Ground
  supports : Ground → Interpolation.Spec → Prop
  format : Value → Ground → Interpolation.Spec → Value → List Value → Code
  finish : Value → Code
  discard : Value → Code

def Piece.valid (t : Text) : Piece Child → Prop
  | .bytes _ => True
  | .field spec ty _ w => t.supports ty spec ∧ spec.width.isNone = w.isSome

def Piece.types (t : Text) : Piece Child → List Ground
  | .bytes _ => []
  | .field _ ty _ w => ty :: (w.toList.map fun _ => t.width)

def emit (m : Machine) (t : Text) (e : Env) (buf : Value) : Piece Child → Code
  | .bytes bs => t.bytes buf bs
  | .field spec ty x w => observe m e [x] fun
      | [v] => .bind (Control.ordered (args w.toList m e)) (t.format buf ty spec v)
      | _ => Choice.bad

def interpolate (m : Machine) (t : Text) (pieces : List (Piece Child)) (e : Env) : Code :=
  .bind t.reserve fun
    | [buf] => .ensure
        (pieces.foldr (fun p rest => sequence (emit m t e buf p) rest) (t.finish buf))
        (fun _ => t.discard buf)
    | _ => Choice.bad

def textType := Ground.native "string"

inductive Surface where
  | update (op : String)
  | odin (name : String)
  | location
  | usingField (name : String)
  | service (kind : Service) (call : Phases.Call)
  | sorted (k : Callee) (v : Invocation)
  | text (manual : Bool) (pieces : List (Piece Unit))

inductive SurfaceAt (m : Machine) (c : CallsAt) (n : NamesAt) (b : Installed)
    (t : Text) (s : Scalars) (odin : Update.NativeOps) : Clause Surface where
  | update {i : Input} (sym : String) (x y : Child) (ty : Ground) (raw : Supply)
      (addr : Bool) (need : Need) (run : Code → Env → Code) (cost : Effects.Trace) :
      Update.operator (sym ++ "=") = some sym → i.here.rule = .extension "emit-assignment" →
      operands i [x,y] → x.edges = [⟨ty,.place addr true,[]⟩] → y.raw = [raw] →
      i.groups = [⟨.each [.place false true,need],2⟩] →
      Update.Selected m c s odin i sym ty y raw need run cost →
      SurfaceAt m c n b t s odin (.update sym) i [x,y] []
        (join [x,y] (fun e => run (x.eval m e) e) [] cost)
  | odin {i : Input} (name : String) (xs : List Child) (op : Primitive) :
      i.here.rule = .inheritOdin .operation → operands i xs →
      odin name (xs.flatMap Child.raw) = some op →
      i.groups = [⟨.expand (op.needs.map fun d => ⟨d,false⟩),xs.length⟩] →
      SurfaceAt m c n b t s odin (.odin name) i xs op.results
        (join xs (fun e => .bind (Control.ordered (args xs m e)) (op.apply i.site))
          (op.permission (xs.flatMap (·.meaning.access))) (op.effects.map fun a => (i.site,a)))
  | location {i : Input} :
      i.here.rule = .extension "names-location" → i.groups = [] →
      SurfaceAt m c n b t s odin .location i [] [.typed n.locationType .constant]
        (join [] (fun _ => values [n.location i.site]) [clear])
  | usingField {i : Input} (name : String) (v : Local) (path : Names.Using.Path) (ty : Ground)
      (r : Authority) :
      i.here.rule = .extension "names-using" → i.groups = [] →
      nearest (n.promoted i.here) name = some (v.slot.declared,path) →
      (∃ entry ∈ i.lex.locals.flatten, entry.2 = v) → pathType n v.ty path = some ty →
      r = fieldRights v.access path →
      SurfaceAt m c n b t s odin (.usingField name) i [] [.typed ty (.place true (r []).isNone)]
        {join [] (fieldAtUse n v.slot.declared path) [r] with source := .load false false}
  | service {i : Input} (kind : Service) (a : Phases.Call) (xs : List Child)
      {out : Meaning} {rs : List Supply} {h : Application.Callable.Header} :
      i.here.rule = kind.rule → resolves n i a → Selection.selects a.selection h →
      serviceAt n b i kind h.key →
      ApplicationAt m c (.call a) {i with here := {i.here with rule := siteRule a}} xs rs out →
      SurfaceAt m c n b t s odin (.service kind a) i xs rs out
  | sorted {i : Input} (k : Callee) (v : Invocation) (xs : List Child) (run : Eval)
      (instanceAt : Sorted.Installed) (name : Origin.NameAt) :
      i.here.rule = .extension "basic-sort" → operands i xs →
      b.sorting.environment = n.environment →
      NameRules.locate n.project n.answers i.site (n.cursor i.here) = some name →
      i.groups = [⟨.written instanceAt.decl v,xs.length⟩] →
      (∀ e, Sorted.meaning b.sorter m.types c.phase.context.tags
        c.phase.context.program.permissions (headAt c) b.forms b.sorting name k i.site instanceAt
        v (xs.map Child.raw) (args xs m e) (run e)) →
      SurfaceAt m c n b t s odin (.sorted k v) i xs (ordinary [.slice instanceAt.element])
        (join xs run [clear] [(i.site,.allocate),(i.site,.opaque)])
  | text {i : Input} (manual : Bool) (pieces : List (Piece Child)) :
      i.here.rule = .extension "format-fields" → operands i (pieces.flatMap Piece.children) →
      i.groups = [dataAt (pieces.flatMap (Piece.types t))] → (∀ p ∈ pieces, p.valid t) →
      SurfaceAt m c n b t s odin (.text manual (pieces.map Piece.shape)) i
        (pieces.flatMap Piece.children) (ordinary [textType])
        (join (pieces.flatMap Piece.children) (interpolate m t pieces) [clear] [(i.site,.allocate)])

end Production.Standard.General.Spec.Calculus
