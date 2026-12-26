import P3GeneralSourceGather

namespace Production.Standard.General.Source.Raw.Collection
open PartC (Site Callee)
open ThorFrontParse (Tree)
open Body Resolved.Core
set_option autoImplicit false

-- The for statement and the comprehension share the judgment for
-- endpoints, typed indices, live places and values. Retain the scope
-- only for the filter and producer. A synthetic procedure introduces
-- no function arguments, capture barrier or independent return type.
structure Extra (c : Context) where
  keys : List Callee
  scope : Lexical
  ty : Ground
  source : Piece c
  positions : List Nat

inductive Domain (c : Context) where
  | interval (data : Interval.Domain c)
  | indexed (data : ArrayIteration.Input c)
  | native (data : Extra c)

variable {c : Context}

def Domain.keys : Domain c → List Callee
  | .interval x => x.keys
  | .indexed x => x.keys
  | .native x => x.keys

def Domain.inside : Domain c → Lexical
  | .interval x => x.scope
  | .indexed x => x.scope
  | .native x => x.scope

def Domain.pieces : Domain c → List (Piece c)
  | .interval x => [x.start,x.bound]
  | .indexed x => [x.source]
  | .native x => [x.source]

-- Odin supplies map entries, set keys or rune/byte offsets. The
-- index type in a map loop is its value type, never an invented int.
def native (c : Context) (bs : Lexical) (f : Form) : Option (Extra c) := do
  let ns ← rangeNames c.unit f.loop
  guard ((← group f.loop "bindings").all (fun n => (header n).kind == "Ident"))
  guard (Sequence.Fold.Catalog.visible (← controlFrame c.unit f.loop (← child f.loop "body"))).isSome
  let x ← expression c bs f.source
  let ty ← x.known
  let slots ← match ty with
    | .map k v => pure [k,v]
    | .set k => pure [k]
    | .native "string" => pure [.native "rune",.native "int"]
    | .dynamic t | .aggregate "fixed-capacity" [("len",.native "int"),("storage",.fixed _ t)] =>
      pure [t,.native "int"]
    | _ => none
  guard (!ns.isEmpty && ns.length ≤ slots.length)
  let kept := (ns.zip slots).zipIdx.filter fun ((n,_),_) => n.name != "_"
  let names := kept.map fun ((n,_),_) => n
  let keys := names.map (fun n => (n.site,c.head.key.2))
  let types := keys.zip (kept.map fun ((_,ty),_) => ty)
  let scope := {bs with frames := ⟨names,[],[]⟩::bs.frames, types := types ++ bs.types}
  let item ← place c (site c.unit f.source) x [(ty,.value)]
  return ⟨keys,scope,ty,item,kept.map Prod.snd⟩

def domain (c : Context) (bs : Lexical) (f : Form) : Option (Domain c) :=
  (Interval.domain c f.loop bs (savedBounds := true)).map .interval <|>
    (ArrayIteration.domain c f.loop bs).map .indexed <|> (native c bs f).map .native

structure Construction (c : Context) where
  atUse : Site
  input : Domain c
  filter : Option (Piece c)
  output : List (Piece c)
  answer : Result

def Construction.parts (x : Construction c) := x.input.pieces ++ x.filter.toList ++ x.output

def operands (c : Context) (bs : Lexical) (t : Tree) (constant := false)
    (expected : Option Ground := none) : Option (Construction c) := do
  let f ← read t
  let written ← f.kind.mapM (Slot.localType c.src c.answers c.unit bs.frames bs.value bs.atUse)
  let src ← domain c bs f
  let inner := src.inside
  let test ← f.test.mapM fun b => do
    place c (site c.unit b) (← expression c inner b) [(.native "bool",.value)]
  let value ← expression c inner f.value
  let [ty] ← value.inferred | none
  let dest ← result written expected constant f.spread f.key.isSome (some ty)
  let items ← match dest.unpack with
    | some fromType => pure [fromType]
    | none => columns dest.target
  let out ← match f.key,items with
    | none,[v] => do pure [← place c (site c.unit f.value) value [(v,.value)]]
    | some k,[kt,v] => do
      let x ← place c (site c.unit k) (← expression c inner k) [(kt,.value)]
      let y ← place c (site c.unit f.value) value [(v,.value)]
      pure [x,y]
    | _,_ => none
  return ⟨site c.unit t,src,test,out,dest⟩

end Production.Standard.General.Source.Raw.Collection
