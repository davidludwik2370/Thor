import P3FinalSyntax

/- Keep source positions for both halves of a signature. A grouped
   field contributes several formals. The metadata in a default is
   attached to the formal, never to the supplied argument. -/
namespace Production.Standard.Final.Signatures
open PartC (Callee Site Value)
open General General.Source General.Spec General.Spec.Calculus
open Source.Sequence.Fold Scopes Written
open ThorFrontParse (Tree)
set_option autoImplicit false

structure SlotText where
  field : Tree
  name : String
  pos : Site
  mode : Calls.Permission
  erased : Bool
  typePort : Bool

def SlotText.ty (x : SlotText) := Raw.child x.field "type"
def SlotText.fill (x : SlotText) := Raw.child x.field "default"
def SlotText.rest (x : SlotText) := x.ty.any (fun t => kind t == "Ellipsis")

-- Native conversion annotations do not change access permissions.
def integerPort (u : Frontend.Unit) (pos : Site) :=
  match (u.pieces.takeWhile (·.pos < pos.2.1)).reverse with
  | tag::hash::sep::_ => ThorFrontParse.txt tag == "any_int" &&
      ThorFrontParse.txt hash == "#" && hash.pos + 1 == tag.pos &&
      ["(",",",";"].contains (ThorFrontParse.txt sep)
  | _ => false

def columns (u : Frontend.Unit) (fs : List Tree) : Option (List SlotText) := do
  let rows ← fs.mapM fun f => do
    guard (kind f == "Field")
    let names ← Raw.group f "names"
    if names.isEmpty then return [SlotText.mk f "_" (Raw.site u f) .inferred false false]
    guard (names.length == 1 || !has f "default")
    names.mapM fun n => do
      guard (["Ident","PolyType"].contains (kind n))
      let m ← if (Raw.details f).promoted || integerPort u (Raw.site u n) then some Calls.Permission.inferred else Raw.Types.modifier u n
      return ⟨f,(Raw.header n).name,Raw.site u n,m,kind n == "PolyType",Raw.typeParameter f⟩
  return rows.flatten

structure SignatureText where
  decl : Place
  sig : Tree
  ins : List SlotText
  outs : List SlotText
  clauses : List Tree

def read (v : Place) : Option SignatureText := do
  guard (Raw.writtenProcedure v.node)
  let sig ← Raw.child v.node "type"
  let ins ← columns v.unit (← Raw.Types.formals sig)
  let outs ← columns v.unit ((Raw.child sig "results").map Raw.children |>.getD [])
  return ⟨v,sig,ins,outs,← Raw.group v.node "where"⟩

def automatic (x : SlotText) :=
  (Raw.details x.field).edits.any fun e => e.2.2 == ":="

def metadata (prior : List SlotText) (x : SlotText) : Option (Bool × Calls.Capture) := do
  let y ← x.fill
  let tag ← if kind y == "Call" then Raw.child y "callee" else some y
  guard (kind tag == "Directive")
  let args ← if kind y == "Call" then Raw.group y "args" else some []
  match (Raw.header tag).name,args with
  | "caller_location",[] => return (automatic x,.location)
  | "caller_expression",[] => return (automatic x,.call)
  | "caller_expression",[n] =>
    let j ← prior.findIdx? fun b => b.name != "_" && ident n b.name
    return (automatic x,.argument j)
  | _,_ => none

-- For value dimensions the path ends at the array, not at its element.
-- Below a callback or record the formal ordinal accounts for grouped names.
structure Witness where
  id : Tree
  dim : Bool
  path : List Inference.Part

def prepend (p : Inference.Part) (hs : List Witness) :=
  hs.map fun w => {w with path := p :: w.path}

def through (fs : Tree) (step : Nat → Inference.Part) (hs : List Witness) : List Witness :=
  let rows := Raw.children fs
  let width := fun f => max 1 ((Raw.group f "names").getD []).length
  rows.zipIdx.flatMap fun (f,j) =>
    let offset := ((rows.take j).map width).sum
    let here := hs.filter fun w => f.span.1 ≤ w.id.span.1 && w.id.span.2 ≤ f.span.2
    (List.range (width f)).flatMap fun i => prepend (step (offset+i)) here

def paths := Raw.fold (α := List Witness) fun t xs =>
  let under := fun label => (Raw.role t (xs.map fun z => (z.1,some z.2)) label).getD []
  match kind t with
  | "PolyType" => ⟨t,false,[]⟩ :: prepend .representation (under "specialization")
  | "ArrayType" =>
    ((under "len").map fun h => {h with dim := true}) ++
    prepend (if has t "len" then .array else .slice) (under "elem")
  | "DynamicArrayType" =>
    if has t "capacity" then prepend (.member 1) (prepend .array (under "elem"))
    else prepend .dynamic (under "elem")
  | "Ellipsis" => prepend .slice (under "expr")
  | "MapType" => prepend .domain (under "key") ++ prepend .range (under "value")
  | "PointerType" | "MultiPointerType" => prepend .pointer (under "elem")
  | "ProcedureType" =>
    let ports := fun k step => (Raw.child t k).toList.flatMap fun fs => through fs step (under k)
    ports "params" .argument ++ ports "results" .result
  | "Field" => under "type"
  | "Fields" | "Paren" => xs.flatMap Prod.snd
  | _ => []

structure Point where
  id : Tree
  atSlot : Inference.Origin
  dim : Bool

def points (slots : List SlotText) : List Point :=
  slots.zipIdx.flatMap fun (x,i) =>
    (x.ty.toList.flatMap paths).map fun w => ⟨w.id,⟨i,w.path⟩,w.dim⟩

def Point.name (p : Point) := (Raw.header p.id).name

def dimensions (h : SignatureText) : List Selection.Dimension :=
  let ds := (points h.ins).filter Point.dim
  (ds.map Point.name).eraseDups.map fun n =>
    ⟨n,(ds.filter (·.name == n)).map Point.atSlot⟩

def patterns (h : SignatureText) : List Inference.Pattern :=
  let ins := (points h.ins).filter (!·.dim)
  let outs := (points h.outs).filter (!·.dim)
  (ins.eraseDupsBy fun a b => a.name == b.name).map fun p =>
    let same := fun q : Point => q.name == p.name
    let uses := (ins.filter same).map (Inference.Occurrence.input ∘ Point.atSlot)
    let results := (outs.filter same).map fun q => Inference.Occurrence.output q.atSlot.index q.atSlot.path
    ⟨p.name,p.atSlot,(ins.filter same).any (fun x => x.atSlot.path.isEmpty && has x.id "specialization"),
      uses ++ results⟩

def order (h : SignatureText) : List String :=
  (h.ins.flatMap fun x =>
    (if x.erased then [(if x.typePort then "$" else "") ++ x.name] else []) ++
    (points [x]).map fun p => (if p.dim then "" else "$") ++ p.name).eraseDups

def interface (h : SignatureText) (d : Declaration) : Prop :=
  let head := d.original
  head.key.1 = h.decl.binder ∧ Raw.pureKind h.decl.unit h.sig = some head.pureFn ∧
    head.convention = Raw.convention h.sig ∧
    d.erased = (h.ins.filter SlotText.erased).map SlotText.name ∧
    d.typeInputs = (h.ins.filter SlotText.typePort).map SlotText.name ∧
    head.inputs.length = h.ins.length ∧ head.outputs.length = h.outs.length ∧
    (∀ j x f, h.ins[j]? = some x → head.inputs[j]? = some f →
      f.name = x.name ∧ f.binder = x.pos ∧ f.param.permission = x.mode ∧
      f.param.variadic = x.rest ∧ f.param.supplied = metadata (h.ins.take j) x) ∧
    (∀ z ∈ h.outs.zip head.outputs,
      z.2.binder = if z.1.name = "_" then none else some (z.1.name,z.1.pos))

end Production.Standard.Final.Signatures
