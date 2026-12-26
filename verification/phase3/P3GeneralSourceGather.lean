import P3GeneralSourceArrayIteration
import P3GeneralGatherBacking

/- The parser uses a synthetic procedure for a comprehension. It is
   neither a call nor a new capture boundary. Recover the actual loop
   and written children and feed them to the ordinary lexical rules. -/
namespace Production.Standard.General.Source.Raw.Collection
open PartC (Site Callee)
open ThorFrontParse (Tree)
open Sequence.Fold Body
set_option autoImplicit false

structure Form where
  loop : Tree
  kind : Option Tree
  source : Tree
  test : Option Tree
  key : Option Tree
  value : Tree
  spread : Bool

def nested (t : Tree) : Bool :=
  fold (fun x xs => (Switch.feature "Comprehension" x).isSome || xs.any Prod.snd) t

def read (t : Tree) : Option Form := do
  let f ← Switch.feature "Comprehension" t
  let proc::tys ← group t "args" | none
  guard (tys.length ≤ 1 && (Switch.feature "ComprehensionBody" proc).isSome)
  let [loop] := children (← child proc "body") | none
  guard ((header loop).kind == "Range" && !nested loop)
  let src ← child loop "expr"
  guard (f.selector == some src.span)
  let [body] := children (← child loop "body") | none
  let (cond,ret) ← if (header body).kind == "If" then do
      let [ret] := children (← child body "body") | none
      pure (some (← child body "cond"),ret)
    else pure (none,body)
  guard ((header ret).kind == "Return")
  let (key,value) ← match ← group ret "values" with
    | [v] => pure (none,v)
    | [k,v] => pure (some k,v)
    | _ => none
  let parts := tys.map (fun x => ("type",x.span)) ++ key.toList.map (fun x => ("key",x.span)) ++
    [("output",value.span)] ++ cond.toList.map (fun x => ("cond",x.span))
  let spread := (details t).attributes.contains ("spread","true")
  guard ((details t).parts == parts && !(spread && key.isSome))
  return ⟨loop,tys.head?,src,cond,key,value,spread⟩

-- Source identity includes the original element and key types. A
-- spread removes exactly one layer. A set and a slice are distinct
-- even if both contain values of the same type.
def columns : Ground → Option (List Ground)
  | .fixed _ e | .slice e | .dynamic e | .set e
  | .aggregate "fixed-capacity" [("len",.native "int"),("storage",.fixed _ e)] => some [e]
  | .map k v => some [k,v]
  | _ => none

def shape : Ground → Calls.Gather.Shape
  | .set _ => some .keys
  | .map .. => some .pairs
  | .dynamic _ | .aggregate "fixed-capacity" _ => some .growing
  | _ => none

def destination (ty : Ground) : Bool :=
  match ty with
  | .slice _ | .dynamic _ | .map .. | .set _ => true
  | _ => false

structure Result where
  target : Ground
  constant : Bool
  unpack : Option Ground

def Result.type (r : Result) (completed : Nat) :=
  match r.constant,r.target with
  | true,.slice e => Ground.fixed completed e
  | _,t => t

-- A runtime context can guide a bare slice. A constant's final extent
-- is determined by the contributions, including filtering and spread.
def result (declared expected : Option Ground) (constant spread pair : Bool)
    (infer : Option Ground) : Option Result := do
  guard (!(constant && declared.isSome) && !(pair && spread))
  let dest ← match declared with
    | some t => do guard (destination t); pure t
    | none => do
      if let some (.slice t) := expected then pure (.slice t)
      else
        let x ← infer
        if spread then
          let [v] ← columns x | none
          pure (.slice v)
        else pure (.slice x)
  guard (expected.all (· == dest))
  if spread then
    let src ← infer
    let fields ← columns src
    guard (Calls.Gather.spreadable (shape dest) (shape src) && columns dest == some fields)
    return ⟨dest,constant,some src⟩
  guard (pair == (shape dest == some .pairs))
  return ⟨dest,constant,none⟩

-- A representation used by the existing gather law must name
-- precisely this source type, including any declared identity.
def input : {c : Gather.Columns} → Gather.Origin c → Ground
  | .single t,.array n => .fixed n t.source
  | .single t,.slice => .slice t.source
  | .single t,.dynamic => .dynamic t.source
  | .single t,.inlineDynamic n => bounded n t.source
  | .single t,.set => .set t.source
  | .pair k v,.map => .map k.source v.source

def outputKind : {c : Gather.Columns} → Gather.Target c → Bool × Ground
  | .single t,.constant => (true,.slice t.source)
  | _,d => (false,Gather.output 0 d)

def Result.matches {c : Gather.Columns} (r : Result) (dst : Gather.Target c)
    (src : Option (Gather.Origin c)) : Prop :=
  outputKind dst = (r.constant,r.target) ∧ src.map input = r.unpack

theorem delivered {c : Gather.Columns} {r : Result} {dst : Gather.Target c} {src}
    (ok : r.matches dst src) (n : Nat) :
    r.type n = Gather.output n dst := by
  obtain ⟨h,_⟩ := ok
  cases r
  cases dst <;> simp [outputKind,Gather.output] at h <;>
    obtain ⟨rfl,rfl⟩ := h <;> rfl

end Production.Standard.General.Source.Raw.Collection
