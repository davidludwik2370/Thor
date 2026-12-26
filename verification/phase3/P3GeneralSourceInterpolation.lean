import P3GeneralSourceArrayStorage
import P3GeneralFormat

/- A format token and its expression children are two views of the
   same bytes. Join them by site and order before constructing any
   value. The suffix grammar never supplies an expression meaning. -/
namespace Production.Standard.General.Source.Raw.Slot.Print
open PartC (Site Callee)
open Sequence.Fold Control Resolved.Core
set_option autoImplicit false

inductive Piece where
  | literal (bs : ThorInput.Bytes)
  | field (value : Site) (spec : Interpolation.Spec) (width : Option Site)

def readPiece : Interpolation.Piece → Option Piece
  | .literal bs => some (.literal bs)
  | .hole h => do
    let spec ← h.format
    let p ← Calls.region h.value
    match spec.width,h.width with
    | some _,none => return .field p spec none
    | none,some ns => return .field p spec (some (← Calls.region ns))
    | _,_ => none

def ports : Piece → List (Site × (Abi → Bool))
  | .literal _ => []
  | .field p spec w => (p,fun ty => Text.accepts ty spec) ::
      w.toList.map (fun q => (q,Text.canSize))

def abi : Ground → Option Abi
  | .native "string" => some (.base (.info .text))
  | t => Body.scalarAbi t

structure Recipe where
  manual : Bool
  parts : List Piece
  types : List Ground

def read (token : Calls.Node) (sites : List Site) (types : List Ground) : Option Recipe := do
  let (manual,chunks) ← Interpolation.parse token
  let parts ← chunks.mapM readPiece
  let required := parts.flatMap ports
  guard (required.map Prod.fst == sites && required.length == types.length)
  guard ((required.zip types).all fun ((_,accepts),ty) => (abi ty).any accepts)
  return ⟨manual,parts,types⟩

theorem aligned {x ps ts recipe} (ok : read x ps ts = some recipe) :
    (recipe.parts.flatMap ports).map Prod.fst = ps ∧ recipe.types = ts ∧ ps.length = ts.length := by
  simp only [read,Bind.bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨⟨_,_⟩,_,parts,_,_,matchSites,_,_,rfl⟩ := ok
  simp [guard] at matchSites
  exact ⟨matchSites.1,rfl,by simp [← matchSites.1,matchSites.2]⟩

-- Compose per field. In particular, evaluating every argument first
-- would let a later field change bytes observed by an earlier one.
def field (p q : Site) (spec : Interpolation.Spec) (value width : Term Item) : Term Item :=
  Formatting.evaluate ⟨value,values,width,fun x y =>
    operations.prim p (.renderField q spec) (x ++ y),fun _ => skip⟩

def pieces : List Piece → List (Term Item) → Option (List (Term Item))
  | [],[] => some []
  | .literal bs::more,args => do
    return values [.data (Calls.textChunk bs)] :: (← pieces more args)
  | .field p spec none::more,v::args => do
    let w := values [Item.data (.number (BitVec.ofNat 64 (← spec.width)))]
    return field p p spec v w :: (← pieces more args)
  | .field p spec (some q)::more,v::w::args => do
    return field p q spec v w :: (← pieces more args)
  | _,_ => none

def render (p : Site) (r : Recipe) (args : List (Term Item)) : Term Item :=
  match pieces r.parts args with
  | some parts => .bind (Control.ordered parts) (operations.prim p .buildText)
  | none => Resolved.malformed "format field arity"

-- A hidden header records each evaluated anonymous argument until
-- expression exit. Unselected branches keep a vacant header. Re-entering
-- a procedure installs a distinct environment even at the same site.
def key (p : Site) : Callee := (p,[("<temporary>",Text.vacant)])

def record (env : Resolved.Env Item) (p : Site) (v : Term Item) : Term Item :=
  match Resolved.read env (key p) with
  | none => v
  | some dst => .bind v fun
    | [x] => sequence (Slot.write p dst x) (values [x])
    | _ => Resolved.malformed "format result arity"

def lifetime (ps : List Site) (env : Equations.Layout.Activation Item)
    (k : Equations.Layout.Activation Item → Term Item) : Term Item :=
  ps.foldr (fun p next e =>
    .bind (Shape.text.create p (.data (Calls.textChunk []))) fun
      | [slot] =>
        let v := (General.slot (key p) false e.serial,slot)
        .ensure (next {e with locals := v :: e.locals}) fun _ =>
          sequence (operations.prim p .release [slot]) (operations.prim p .retire [slot])
      | _ => Resolved.malformed "format header") k env

theorem ordinary (env : Resolved.Env Item) (p : Site) (v : Term Item)
    (absent : Resolved.read env (key p) = none) : record env p v = v := by
  simp [record,absent]

end Production.Standard.General.Source.Raw.Slot.Print
