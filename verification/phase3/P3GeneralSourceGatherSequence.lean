import P3GeneralSourceGatherRun

/- One concrete instance of the general construction, reusing the
   ordinary successful allocation profile. The same private buffer
   grows on each contribution. Slices acquire their own exact length
   backing. A dynamic result takes the original buffer and capacity. -/
namespace Production.Standard.General.Source.Raw.Collection
open PartC (Site)
open ThorFrontParse (Tree)
open Body Resolved.Core Control Equations
set_option autoImplicit false

def accepted (out : Item) := values [out,Item.data (.flag true)]

def append (p : Site) (w : Window) (n : Nat) : List Item → Term Item
  | [] => accepted (.buffer w n)
  | x::xs =>
    match Fixed.pack [x] with
    | some value => Grow.room p w (Grow.target (w.size/8) n 1 true) fun v =>
        .action (.store p v (n*8) value (append p v (n+1) xs))
    | none => Resolved.malformed "collection element"

def builder (p : Site) (unpack dynamic : Bool) : Iteration.Builder Item where
  test := operations.truth
  insert b vs := match b with
    | .buffer w n =>
      if unpack then
        .bind (Spread.run p none vs) fun
          | [.contribution none xs] => append p w n xs
          | _ => Resolved.malformed "spread delivery"
      else append p w n vs
    | _ => Resolved.malformed "construction buffer"
  complete b := match b with
    | .buffer w n =>
      if dynamic then accepted b else
      Resolved.Core.Sequence.freshView p (8*n) fun dst =>
        Resolved.Core.Sequence.move p 8 dst w fun _ =>
          sequence (Slot.dispose p b) (accepted (.data (.view dst)))
    | _ => Resolved.malformed "collection result"
  release b := Slot.dispose p b

variable {c : Body.Context}

-- The acquisition is a real, empty dynamic header. Its effects are
-- visible to the same permission and allocation checks as a manual
-- construction. The output sink applies only to this new storage.
def initial (c : Body.Context) (p : Site) : Option (Piece c) :=
  let b := Slot.Buffer.grow .make
  place c p (.series ⟨p,.buffer b,b.output⟩ [] []) [(Slot.ints,.value)]

def supports (x : Construction c) : Bool :=
  (!x.answer.constant && (x.answer.target == .slice (.native "int") ||
    x.answer.target == Slot.ints)) &&
  (match x.answer.unpack with
   | none | some (.slice _) | some (.fixed ..) | some (.dynamic _) => true
   | _ => false) &&
  match x.input with
  | .interval i => Scalars.integralType i.rep
  | .indexed a =>
    !(a.spec.elementName && !a.spec.ref && (match a.spec.elem with | .fixed .. => true | _ => false))
      && (a.extent.isSome || (Slot.inlineType a.spec.elem).any (·.size > 0) ||
        (match a.ty with | .aggregate "soa[]" _ => true | _ => false))
  | .native _ => false

def value (x : Construction c) (sink : Sink) : Option (Piece c) := do
  guard (supports x && c.head.convention != "contextless")
  let p := x.atUse
  let acquire ← initial c p
  let start := x.input.pieces
  let entry ← match x.input with
    | .interval i => some i.entry
    | .indexed a => some a.entry
    | .native _ => none
  let b := builder p x.answer.unpack.isSome (x.answer.target == Slot.ints)
  let code ← Layout.compose [c.head.key] p (.extension "collection-build")
    (acquire.code :: start.map Piece.code) [(x.answer.target,.value)]
    (fun env _ args => match args with
      | first::sources => .bind first fun
        | [w] => build x env b w (Control.ordered sources)
        | _ => Resolved.malformed "acquisition width"
      | _ => Resolved.malformed "collection inputs")
  let output ← match x.filter with
    | none => pure x.output
    | some test => do
      let [use] := test.uses | none
      pure (test :: x.output.map (guarded use.operand true))
  let parts := acquire.mark [sink] :: start ++ output.map (guarded entry true)
  return ⟨code,parts.flatMap Piece.targets,false,false,parts.flatMap Piece.tests,
    parts.flatMap Piece.uses,.unknown⟩

-- Lexical bindings use the ordinary declaration scope and cleanup
-- continuation. The body begins only after the whole result exists.
def intro (c : Body.Context) (env : Lexical) (t : Tree) : Option (Intro c) := do
  guard (variableGroup t)
  let [rhs] ← group t "values" | none
  let [n] ← localNames c.unit t | none
  guard (n.name != "_")
  let owners ← markers c t [n]
  let (expect,inspected) ← annotationAt c env t
  guard (owners.isEmpty || expect.isNone)
  let x ← operands c env (Opt.ungroup rhs) false expect
  let ty := x.answer.target
  let key := (n.site,c.head.key.2)
  let canWrite := !(details t).edits.any (·.2.2 == "=")
  let sink := if owners.isEmpty then Sink.bind key ty canWrite else .auto key (canWrite || ty == Slot.ints)
  let tag := if !owners.isEmpty then Source.Rule.extension "scope-owner"
    else if canWrite then .inheritOdin .declaration else .extension "binding-immutable"
  return ⟨site c.unit t,tag,[(key,ty)],[← value x sink],canWrite,[false],owners,templateType c env t,inspected⟩

end Production.Standard.General.Source.Raw.Collection
