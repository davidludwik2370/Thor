import P3GeneralSourceSwitch

namespace Production.Standard.General.Source.Raw.Body.Interval
open PartC (Callee Site)
open ThorFrontParse (Tree)
open Sequence.Fold Resolved.Core Control Equations
set_option autoImplicit false

-- The current value is a read-only binding. Advance its private cursor
-- only on a normal exit or a continue targeting this loop. By then the
-- body's own defers have run. A transfer to another label passes through.
def after (label : Site) (advance : Term Item) : Exit Item → Term Item
  | .normal _ => advance
  | .again p l => if label = l then advance else .finish (.again p l)
  | r => .finish r

theorem continueHere (p l a) : after l a (.again p l) = a := by simp [after]
theorem skipOuter {l k} (h : l ≠ k) (p a) :
    after l a (.again p k) = .finish (.again p k) := by simp [after,h]

def doneAt (label : Site) : Term Item := .finish (.leave label label)

def next (p : Site) (inclusive : Bool) (slot here top one : Item) : Term Item :=
  let op := ScalarOp.primitive (match one with | .nativeWord .. => true | _ => false) .add
  let advance := Term.bind (operations.prim p op [here,one]) fun
    | [v] => operations.write p slot v
    | _ => Resolved.malformed "range increment"
  if inclusive then
    branch operations.truth (operations.prim p (.binary .eq) [here,top]) (doneAt p) advance
  else advance

-- Lower is evaluated once. Re-evaluate upper before every test, keeping
-- the value for this visit so an inclusive final continue cannot wrap
-- the counter or run upper again.
def run (p : Site) (rep : ScalarRep) (inclusive : Bool) (one : Item)
    (lower upper : Term Item) (visit : Item → Nat → Term Item) : Term Item :=
  .bind lower fun vs => cells [(p,.leaf rep)] vs fun
    | [slot] =>
      let test := Term.bind (operations.prim p .load [slot]) fun
        | [here] => Term.bind upper fun
          | [top] =>
            let op : Calls.Op := if inclusive then .le else .lt
            let onVisit := Term.handle (.fresh (visit here)) (after p (next p inclusive slot here top one))
            branch operations.truth (operations.prim p (.binary op) [here,top]) onVisit (doneAt p)
          | _ => Resolved.malformed "range upper endpoint"
        | _ => Resolved.malformed "range cursor"
      .loop p test skip
    | _ => Resolved.malformed "range lower endpoint"

def annotation (c : Context) (bs : Lexical) (b : Tree) : Option Ground := do
  let spelling ← child b "value"
  Slot.localType c.src c.answers c.unit bs.frames bs.value bs.atUse spelling

def common (lo hi : Operand) : Option Ground := do
  if let some t := lo.known <|> hi.known then return t
  let [x] ← lo.inferred | none
  let [y] ← hi.inferred | none
  guard (ScalarOp.number x && ScalarOp.number y)
  return if x == .native "int" then y else x

structure Domain (c : Context) where
  keys : List Callee
  scope : Lexical
  typed : Bool
  rep : ScalarRep
  one : Item
  inclusive : Bool
  start : Piece c
  bound : Piece c
  entry : Operand

-- Endpoints and any annotation use the surrounding environment.
-- Only the loop body gains the value name.
def domain (c : Context) (t : Tree) (bs : Lexical) (savedBounds := false) : Option (Domain c) := do
  let p := site c.unit t
  let [b] ← group t "bindings" | none
  let typed := (header b).kind == "FieldValue"
  let name ← if typed then child b "field" else pure b
  guard ((header name).kind == "Ident")
  let domain ← child t "expr"
  let interval := Opt.ungroup domain
  let op := (header interval).op
  guard ((header interval).kind == "Binary" && ["..<","..="].contains op)
  let low ← child interval "left"
  let high ← child interval "right"
  let lo ← expression c bs low
  let hi ← expression c bs high
  let ty ← if typed then annotation c bs b else common lo hi
  guard (ScalarOp.number ty)
  let rep ← reprOf ty
  let one ← Constant.asType (.literal (.whole 1)) ty
  let x := site c.unit low
  let y := site c.unit high
  let start ← place c x lo [(ty,.value)]
  let bound ← place c y hi [(ty,.value)]
  let incl := op == "..="
  let check ← ScalarOp.binary (site c.unit interval) (if incl then "<=" else "<") ty
  -- Only an ordinary loop exposes constant endpoints to Odin's
  -- static range check. A comprehension saves the two operands first.
  -- The comparison then determines whether there are any visits.
  if let (false,some a,some b) := (savedBounds,lo.scalar,hi.scalar) then
    guard ((Switch.domain p).test (if incl then .le else .lt) (← a.asType ty) (← b.asType ty))
  let entry := Operand.compute check [x,y] [lo,hi]
  guard (Catalog.visible (← controlFrame c.unit t (← child t "body"))).isSome
  let vars := (← rangeNames c.unit t).filter (·.name != "_")
  let keys : List Callee := vars.map (fun d => (d.site,c.head.key.2))
  let frame : Catalog.Block := ⟨vars,[],[]⟩
  let env := {bs with frames := frame :: bs.frames, types := keys.map (·,ty) ++ bs.types,
                      jumps := ⟨some p,some p,none⟩}
  return ⟨keys,env,typed,rep,one,incl,start,bound,entry⟩

def assemble (c : Context) (t : Tree) (bs : Lexical)
    (body : Lexical → Attempt (Piece c)) : Attempt (Piece c) := do
  let p := site c.unit t
  let ⟨keys,env,typed,rep,one,incl,loPart,hiPart,entry⟩ ← domain c t bs
  let step := guarded entry true (← preceding (fun _ => loPart.uses ++ hiPart.uses) (body env) (some (entry,true)))
  guard (!step.later)
  let tag := if typed then Source.Rule.extension "loop-typed" else .inheritOdin .branch
  let code ← Layout.compose [c.head.key] p tag [loPart.code,hiPart.code] []
    (fun env _ args => match args with
      | [a,b] => run p rep incl one a b fun v =>
         resume keys env step.code (if keys.isEmpty then [] else [v])
      | _ => Resolved.malformed "range endpoints")
  let all := [loPart,hiPart,step]
  return ⟨code,all.flatMap Piece.targets,false,false,all.flatMap Piece.tests,all.flatMap Piece.uses,.unknown⟩

end Production.Standard.General.Source.Raw.Body.Interval
