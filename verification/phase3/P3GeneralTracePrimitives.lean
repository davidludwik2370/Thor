import P3GeneralTraceCells

namespace Production.Standard.General.History.SourcePlace.Calls.Replay
open PartC Control Lifetime Resolved
set_option autoImplicit false

def scalar : Standard.Calls.Datum → Option Datum
  | .number i => some (.int i.toInt)
  | .flag b => some (.flag b)
  | _ => none

def nativeValue : Datum → Option Standard.Calls.Datum
  | .int i => some (.number (BitVec.ofInt 64 i))
  | .flag b => some (.flag b)
  | _ => none

def display (v : Datum) : Option String :=
  (nativeValue v).bind fun item => Core.Fixed.render (.data item)

def stdout (site : Site) (vs : List Datum) : Code :=
  match vs.mapM display with
  | none => malformed "unsupported display"
  | some lines =>
    .action (.advance site (Effect.io "stdout"
      (ThorFrontResolve.spelling (String.intercalate " " lines ++ "\n"))) skip)

def protect {t : Representation Ground} (x : Held t) : Held t :=
  let c : Cell t := ⟨Core.Fixed.protect (route x).allocation,x.place.cell.size⟩
  {x with place := {x.place with cell := c}}

def op (site : Site) : Core.Operation → List Datum → Code
  | .initialize (.base .bool),[] => values [.flag false]
  | .initialize (.base .int),[] => values [.int 0]
  | .makeView,[.int n] => create site n
  | .localCell .int,[.int n] => newCell wordInt site (bits n).raw .item
  | .localCell .bool,[.flag b] => newCell boolean site (booleanBits b).raw .truth
  | .length,[.slice _ n _] => values [.int n]
  | .scopedOwner,[v] | .runtimeBarrier,[v] => values [v]
  | .protect,[.slice elem n x] => values [.slice elem n (protect x)]
  | .subscript native kind,.slice _ _ x :: args =>
    match args.mapM index with
    | some is => select site native kind x is
    | _ => malformed "index operand"
  | .observe native,[.slice _ _ x,.int i] =>
    .bind (select site native .item x [i]) fun
      | [v] => load site v
      | _ => malformed "selection"
  | .load,[v] => load site v
  | .retire,[.truth x] => drop x site skip
  | .retire,[.item x] => drop x site skip
  | .release,[.slice _ _ x] => drop x site skip
  | .negate,[.flag b] => values [.flag (!b)]
  | .binary b,[l,r] =>
    match (do scalar (← Core.Search.compare b (← nativeValue l) (← nativeValue r))) with
    | some value => values [value]
    | none => malformed "binary type"
  | .println,xs => stdout site xs
  | _,_ => malformed "unrepresented operation"

-- A lexical registration is a silent, non-memory event. Its source
-- identity is stored on the control instruction. It cannot pay a debt.
-- A read-only formal can retain the owner's ticket for validation,
-- but a local copy of that borrow cannot become a cleanup target.
def register : List Datum → Code
  | [] => skip
  | v::vs =>
    match location v with
    | some a =>
      if a.allocation.owner.isSome && a.allocation.mutable then .located a (.advance none none (register vs))
      else register vs
    | none => register vs

inductive Action where
  | ordinary (o : Core.Operation)
  | names

def operations : Operations Datum Action where
  prim p token vs := match token with
    | .ordinary o => op p o vs
    | .names => register vs
  write := write
  truth vs := match vs with | [.flag true] => true | _ => false
  target _ := none
  domain _ _ := none
  finishRows _ _ _ := malformed "comprehension"
  bindLocal s v := rebind s false v

theorem localSlot (s : Slot) {t n} (x : Held (extent t n)) :
    location (operations.bindLocal s (.slice t n x)) =
      some (route (bindRef x s false)) ∧
      (route (bindRef x s false)).lineage = (route x).localSlot :: (route x).lineage :=
  ⟨rfl,rfl⟩

theorem protectedPath {t} (x : Held t) :
    (route (protect x)).allocation.mutable = false ∧
      (route (protect x)).allocation.owner = none ∧
      (route (protect x)).epoch = (route x).epoch := by
  simp [route,protect,Located.capture,Authority.restrict,Core.Fixed.protect,Core.Fixed.borrow]

end Production.Standard.General.History.SourcePlace.Calls.Replay
