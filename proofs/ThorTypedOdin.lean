import ThorTyped

/- Typed target operations. Temporaries in this representation are lexical
   registers, with no ability to capture an imported name or escape. -/
namespace ThorTyped
namespace Odin

structure Test where
  readSlot : Key
  applyTo : Option (Site × Key)
  compare : ThorTranslation.Rel
  jump : Nat
  deriving DecidableEq

inductive Term where
  | word (n : Int)
  | constant (b : Bool)
  | omit
  | slot (k : Key)
  | minus (operand : Term)
  | between (upper : ThorTranslation.Rel) (invert : Bool) (value low high : Term)
  | dispatch (saved : Term) (tests : List Test) (otherwise : Nat)
  | branch (test yes no : Term)
  | apply (p : Site) (callee : Key) (x : Term)
  | direct (p : Site) (checked addr : Bool) (key : Key) (extent : Nat) (position : Int)
  | subscript (p : Site) (checked normalize addr : Bool) (array index : Term)
  | section (p : Site) (checked normalize : Bool) (order : List ThorIndexProgram.Slot)
      (base start stop : Term)
  | move (p : Site) (dst src : Term)
  | verify (p : Site) (enabled : Bool) (test : Term)
  | block (stmt tail : Term)
  | leave (result : Term)
  deriving DecidableEq

structure Program where
  api : Interface
  code : Term

def present : Term → Bool
  | .omit => false
  | _ => true

-- Validate register initialization independently of the producer's plan.
-- Both permutations initialize the registers, though they can differ in effects.
def initialized (order : List ThorIndexProgram.Slot) (l r : Term) :=
  decide order.Nodup && (order.contains .low == present l) &&
    (order.contains .high == present r)

def testOK (c : Config) (h : Interface) (t : Test) :=
  c.fits t.jump && h.lookup t.readSlot == some .int &&
  match t.applyTo with
  | some (site,k) => site.ok && h.effects.calls && h.imports.contains k
  | none => true

def infer (c : Config) (h : Interface) : Term → Option TypeOf
  | .word n => if c.fits n then some .int else none
  | .constant _ => some .flag
  | .omit => some .absent
  | .slot k => h.lookup k
  | .minus x => if infer c h x == some .int then some .int else none
  | .between _ _ x l r =>
    if [infer c h x,infer c h l,infer c h r] == [some .int,some .int,some .int] then
      some .flag else none
  | .dispatch x ts other =>
    if infer c h x == some .int && ts.all (testOK c h) && c.fits other
    then some .int else none
  | .branch b x y => do
    guard (infer c h b == some .flag)
    let t ← infer c h x
    guard (t != .absent && infer c h y == some t)
    return t
  | .apply p k x =>
    if p.ok && h.effects.calls && h.imports.contains k && infer c h x == some .int
    then some .int else none
  | .direct p _ addr k n j => do
    let .view w ← h.lookup k | none
    guard (p.ok && h.extent k == some n)
    guard (decide (0 ≤ j ∧ j < n))
    guard (if addr then w && h.effects.writes else h.effects.reads)
    return if addr then .place else .int
  | .subscript p _ _ addr a j => do
    let .view w ← infer c h a | none
    guard (p.ok && infer c h j == some .int)
    guard (if addr then w && h.effects.writes else h.effects.reads)
    return if addr then .place else .int
  | .section p _ _ order a l r =>
    if initialized order l r then do
      let .view w ← infer c h a | none
      let lo ← infer c h l
      let hi ← infer c h r
      guard (p.ok && (lo == .int || lo == .absent) && (hi == .int || hi == .absent))
      return .view w
    else none
  | .move p d x =>
    if p.ok && h.effects.writes && infer c h d == some .place && infer c h x == some .int
    then some .unit else none
  | .verify p _ x => if p.ok && infer c h x == some .flag then some .unit else none
  | .block x y => do
    guard (infer c h x == some .unit)
    let t ← infer c h y
    guard (t != .absent)
    return t
  | .leave x => if infer c h x == some h.result then some .unit else none

def valid (c : Config) (p : Program) : Bool :=
  p.api.ok c && infer c p.api p.code == some p.api.result

def adjust (normalize : Bool) (size : Nat) (n : Int) :=
  if normalize then ThorTranslation.widen size n else n

def address (p : Site) (checked norm addr : Bool) (a j : Value) : Action :=
  match a,j with
  | .slice v, .num n =>
    let atCell := ThorTranslation.nativeLocation v (adjust norm v.size n) addr
    access checked p (ThorSemantics.bind atCell (fetch v addr))
  | _,_ => bad

def directAt (p : Site) (checked addr : Bool) (size : Nat) (j : Int) : Value → Action
  | .slice v => if v.size = size then address p checked false addr (.slice v) (.num j) else bad
  | _ => bad

def loadBound (d : Int) : Value → Option Int
  | .num j => some j
  | .absent => some d
  | _ => none

def sectionAt (p : Site) (checked norm : Bool) (a l r : Value) : Action :=
  match a with
  | .slice v =>
    match loadBound 0 l, loadBound v.size r with
    | some x, some y =>
      let op := ThorTranslation.nativeSlice v (adjust norm v.size x) (adjust norm v.size y)
      access checked p (ThorSemantics.bind op (fun u => ThorSemantics.done (.slice u)))
    | _,_ => bad
  | _ => bad

def registers (lo hi : Action) (finish : Value → Value → Action) :
    List ThorIndexProgram.Slot → Value → Value → Action
  | [], l, r => finish l r
  | .low :: rest, _, r => bind lo (fun l => registers lo hi finish rest l r)
  | .high :: rest, l, _ => bind hi (fun r => registers lo hi finish rest l r)

def compareRange (upper : ThorTranslation.Rel) (invert : Bool) (a l r : Value) : Action :=
  match a,l,r with
  | .num x,.num y,.num z => pureValue (.bit (ThorTranslation.predicate upper invert x y z))
  | _,_,_ => bad

def jumps (c : Config) (i : Input) (saved : Value) (other : Nat) : List Test → Action
  | [] => pureValue (.num other)
  | t :: rest =>
    let x := argumentValue i t.readSlot
    let reg := match t.applyTo with
      | some (p,k) => bind x (invoke c i p k)
      | none => x
    bind reg fun b => match saved,b with
    | .num a,.num n =>
      if ThorTranslation.compareInt t.compare a n then pureValue (.num t.jump)
      else jumps c i saved other rest
    | _,_ => bad

def eval (c : Config) (i : Input) : Term → Action
  | .word n => pureValue (.num n)
  | .constant b => pureValue (.bit b)
  | .omit => pureValue .absent
  | .slot k => argumentValue i k
  | .minus x => bind (eval c i x) fun
    | .num n => pureValue (.num (c.wrap (-n)))
    | _ => bad
  | .between op inv x l r =>
    bind (eval c i x) fun v => bind (eval c i l) fun low =>
      bind (eval c i r) (compareRange op inv v low)
  | .dispatch x ts other => bind (eval c i x) fun saved => jumps c i saved other ts
  | .branch b yes no => bind (eval c i b) fun
    | .bit true => eval c i yes
    | .bit false => eval c i no
    | _ => bad
  | .apply p k x => bind (eval c i x) (invoke c i p k)
  | .direct p checked addr k n j => bind (argumentValue i k) (directAt p checked addr n j)
  | .subscript p checked norm addr a j =>
    bind (eval c i a) fun v => bind (eval c i j) (address p checked norm addr v)
  | .section p checked norm order a l r => bind (eval c i a) fun v =>
    registers (eval c i l) (eval c i r) (sectionAt p checked norm v) order .absent .absent
  | .move p d x => bind (eval c i d) fun place => bind (eval c i x) (store p place)
  | .verify p enabled x => if enabled then bind (eval c i x) fun
      | .bit true => pureValue .unit
      | .bit false => failAt p .assertion
      | _ => bad
    else pureValue .unit
  | .block x y => bind (eval c i x) (fun _ => eval c i y)
  | .leave x => bind (eval c i x) (fun v s => ⟨.returned v,s⟩)

def run (c : Config) (p : Program) (i : Input) :=
  eval c i p.code ⟨i.memory,[]⟩

def meaning : ThorBoundary.Meaning Program Config Input Interface Observation where
  valid c t := valid c t = true
  api _ t := t.api
  permits c t i := accepts c t.api i = true
  observes c t i o := run c t i = o

end Odin
end ThorTyped
