import P3CallBody
import P3SeriesRuntime
import P3GatherRuntime

/- One dynamically fresh activation per call. The caller saves its
   operands, unwinding state, lexical cells and pending defers but never
   saves the shared heap. A helper cannot restore a freed allocation. -/
namespace Production.Standard.Calls
open PartC
open Flow (Instruction)
set_option autoImplicit false

structure Scope where
  todo : List Step
  cleanup : List (Site × Site) := []
structure Frame where
  scopes : List Scope
  cells : List (Site × Datum)
  stack : List Datum := []
  returning : Bool := false
structure State where
  frame : Frame
  saved : List Frame := []

def Frame.write (f : Frame) (slot : Site) (v : Datum) :=
  {f with cells := (slot,v)::f.cells.filter (fun item => item.1 != slot)}

def activate (f : Function) (args : List Datum) : Frame :=
  {scopes := [⟨f.code,[]⟩],cells := (f.head.params.map (·.2.atName)).zip args}

def applyOp (op : Op) (x y : Datum) : Option Datum := do
  if op == .eq then return .flag (x == y)
  if op == .ne then return .flag (x != y)
  let .number a := x | none
  let .number b := y | none
  match op with
  | .add => return .number (a+b)
  | .sub => return .number (a-b)
  | .mul => return .number (a*b)
  | .lt => return .flag (a.slt b)
  | .gt => return .flag (b.slt a)
  | .le => return .flag (!b.slt a)
  | .ge => return .flag (!a.slt b)
  | _ => none

def encode : Datum → Option Value
  | .number x => some (Pilot.encode x)
  | .flag b => some ⟨"bool",[if b then 1 else 0],[]⟩
  | .view w => do
    guard (w.size % 8 == 0 && w.size / 8 < 2^63)
    let count := Pilot.encode (BitVec.ofNat 64 (w.size / 8))
    return ⟨"[]int",List.replicate 8 0 ++ count.bits,[(0,w.base)]⟩
  | .textOwner w => do
    guard (w.size < 2^63)
    let count := Pilot.encode (BitVec.ofNat 64 w.size)
    return ⟨"string",List.replicate 8 0 ++ count.bits,[(0,w.base)]⟩
  | .record raw => some raw
  | .batch _ | .pointer _ | .invalid _ => none

-- Logical pointer references reside at offset zero of a slice header.
-- A client can supply an empty slice, which has no dereferenceable row.
def decode (t : Ty) (v : Value) : Option Datum := do
  guard (t.native == v.ty && v.bits.all (· < 256))
  match t with
  | .int =>
    guard (v.bits.length == 8 && v.references.isEmpty)
    return .number (Pilot.decode v)
  | .bool =>
    guard ((v.bits == [0] || v.bits == [1]) && v.references.isEmpty)
    return .flag (v.bits == [1])
  | .record s =>
    guard (v.bits.length == s.layout.width && v.references.isEmpty &&
      s.boolBytes.all (fun i => v.bits[i]?.any (· ≤ 1)))
    return .record v
  | .info d =>
    guard (v.references.isEmpty && (d.value == .text || v.bits.length == 8))
    return .record v
  | .table _ | .formal _ | .callback _ | .zipped _ => none
  | .slice =>
    guard (v.bits.length == 16)
    let n := (Pilot.decode {v with bits := v.bits.drop 8}).toNat
    guard (n < 2^63)
    if n == 0 && v.references.isEmpty then return .view ⟨⟨0,0,0⟩,0,true,none⟩
    let [(0,r)] := v.references | none
    return .view ⟨r,n*8,true,none⟩

-- These records contain only reference-free fields. Store by physical
-- offset after evaluating the initializers in their source order.
def insertField (bits : ThorInput.Bytes) (item : Field × Datum) : Option ThorInput.Bytes := do
  let (f,d) := item
  let v ← encode d
  guard (v.ty == f.ty.name && v.bits.length == f.ty.width && v.references.isEmpty &&
    f.offset + f.ty.width ≤ bits.length)
  return bits.take f.offset ++ v.bits ++ bits.drop (f.offset + f.ty.width)

def buildRecord (s : Shape) (fields : List Field) (actual : List Datum) : Option Datum := do
  guard (actual.length == fields.length)
  let bits ← (fields.zip actual).foldlM insertField (List.replicate s.layout.width 0)
  decode (.record s) ⟨s.layout.identity,bits,[]⟩

def project (raw : Value) (f : Field) : Option Datum := do
  guard (f.offset + f.ty.width ≤ raw.bits.length && raw.references.isEmpty)
  decode f.ty (bytesAt 8 raw f.offset f.ty.width f.ty.name)

-- Ordinary external data operands use the ABI reader. A callback supplied
-- by a package client uses a logical relocation to a linked symbol,
-- never a raw byte string treated as arbitrary callable code. Zero is nil.
def argument (fs : Package) (shared : Shared) (b : Binding) (v : Value) : Option Datum := do
  let .callback a := b.ty | decode b.ty v
  guard (v.ty == a.abi && v.bits == List.replicate 8 0)
  if v.references.isEmpty then return .pointer none
  let [(0,id)] := v.references | none
  let [(_,key,[])] := shared.callbacks.filter (·.1 == id) | none
  let g ← fs.lookup key
  guard (!privateDefault g.head.symbol && a.accepts (← g.head.arrow))
  return .pointer (some ⟨g.head.decl,key,none⟩)

def enter (fs : Package) : Context → Option State
  | .start .. => do return ⟨activate (← fs.lookup "main") [],[]⟩
  | .invoke name raw shared => do
    guard (name != "main" && !privateDefault name)
    let (_,f) ← fs.find? fun (_,g) => g.head.symbol == name &&
      g.head.params.map (·.2.ty.native) == raw.map Value.ty
    guard (raw.length == f.head.params.length)
    let args ← (f.head.params.zip raw).mapM (fun (param,x) => argument fs shared param.2 x)
    return ⟨activate f args,[]⟩

def resume (f : Frame) (saved : List Frame) : Option (Instruction State) := do
  match saved with
  | [] => return .stop (.returned (← f.stack.mapM encode))
  | parent::rest => return .advance none none ⟨{parent with stack := f.stack ++ parent.stack},rest⟩

-- A statement switch supplies a separate break target. It does not
-- accept a continue. An intervening switch is unwound along with any
-- surrounding branch on the way to an enclosing loop.
def destination (p : Site) (again : Bool) : List Step → Option (List Step)
  | .loop q test body :: tail =>
    if p == q then some (if again then .loop q test body::tail else tail) else none
  | .finishSwitch q :: tail => if !again && p == q then some tail else none
  | _ => none

-- The outer scope carries the retry instruction for a reached loop.
-- Clear only work left in abandoned scopes. Draining cleanup remains
-- a sequence of ordinary transitions, including any failed releases.
def jumpTo (p : Site) (resumeLoop : Bool) : List Scope → Option (List Scope)
  | [] => none
  | scope::more => do
    if let some tail := destination p resumeLoop scope.todo then
      return {scope with todo := tail}::more
    return {scope with todo := []}::(← jumpTo p resumeLoop more)

def chunk : Datum → Option ThorInput.Bytes
  | .record value => do
    guard (value.ty == "string" && value.references.isEmpty)
    return value.bits
  | _ => none

def scalarField : Datum → Option Interpolation.Scalar
  | .number x => some (.number x.toInt)
  | .flag b => some (.flag b)
  | other => Interpolation.Scalar.text <$> chunk other

-- Both immediate and deferred deletion distinguish a literal with
-- no backing from an allocated window, even at a byte length of zero.
def releaseValue (p : Site) (d : Datum) (after : State) : Option (Instruction State) := do
  if chunk d == some [] then return .advance none none after
  return .release p (← d.storage) after

def advance (s : State) (k : Step) (tail : List Step) (pending : List (Site × Site))
    (outer : List Scope) (fs : Package) : Option (Instruction State) := do
  let f := s.frame
  let frames := (⟨tail,pending⟩ : Scope)::outer
  let next := {f with scopes := frames}
  let continueWith := fun v => State.mk {next with stack := v} s.saved
  let inject := fun code vs => State.mk {next with scopes := ⟨code ++ tail,pending⟩::outer, stack := vs} s.saved
  let nest := fun code vs => State.mk {next with scopes := ⟨code,[]⟩::frames,stack := vs} s.saved
  let quiet := fun vs => Instruction.advance none none (continueWith vs)
  match k with
  | .start p => return .advance p none (continueWith f.stack)
  | .push v => return quiet (v::f.stack)
  | .required .. | .candidate .. | .retained .. => none
  | .barrier _ | .finishSwitch _ | .openFields .. => return quiet f.stack
  | .read _ name => return quiet ((← f.cells.lookup name)::f.stack)
  | .negate =>
    let .flag b::vs := f.stack | none
    return quiet (.flag (!b)::vs)
  | .duplicate =>
    let v::_ := f.stack | none
    return quiet (v::f.stack)
  | .interval closed => return quiet (← Decision.inside closed f.stack)
  | .reduce op count _ =>
    guard (count ≤ f.stack.length)
    let v ← reduceValues op (f.stack.take count).reverse
    return quiet (v :: f.stack.drop count)
  | .arithmetic p op shape _ =>
    let b::a::vs := f.stack | none
    let some v := calculate op shape a b |
      if op == .power then return .stop (.trapped p "negative integer exponent") else none
    return quiet (v::vs)
  | .binary op =>
    let b::a::vs := f.stack | none
    return quiet ((← applyOp op a b)::vs)
  | .short skip rhs =>
    let .flag b::vs := f.stack | none
    if b == skip then return quiet f.stack
    return .advance none none (inject rhs vs)
  | .construct shape fields =>
    guard (fields.length ≤ f.stack.length)
    let result ← buildRecord shape fields (f.stack.take fields.length).reverse
    return quiet (result :: f.stack.drop fields.length)
  | .project field =>
    let .record raw::vs := f.stack | none
    return quiet ((← project raw field)::vs)
  | .generic p name actual =>
    return .advance none none (inject [.call p (instanceKey name actual) actual.length] f.stack)
  | .indirect p a checked =>
    -- The callee sits *below* the already evaluated actuals. Its
    -- source cell may have changed while evaluating those arguments.
    let n := a.inputs.length
    let .pointer addr :: rest := f.stack.drop n | none
    let some target := addr |
      if checked then return .stop (.trapped p "Cannot call a nil fn callback")
      else return .indirect p none (continueWith rest)
    let g ← fs.lookup target.key
    guard (a.accepts (← g.head.arrow))
    let parent := {next with stack := rest}
    let args := (f.stack.take n).reverse
    return .indirect p (some g.head.decl) ⟨activate g args,parent::s.saved⟩
  | .call p key count =>
    let g ← fs.lookup key
    guard (g.head.params.length == count && count ≤ f.stack.length)
    let parent := {next with stack := f.stack.drop count}
    let args := (f.stack.take count).reverse
    return .advance p none ⟨activate g args,parent::s.saved⟩
  | .unpack count => return quiet (← Parallel.arrange (List.replicate count false) f.stack)
  | .abort p (.jump target again) =>
    let outside ← jumpTo target again outer
    guard f.stack.isEmpty
    return .advance p none ⟨{f with scopes := ⟨[],pending⟩::outside},s.saved⟩
  | .abort p (.panic text) => return .stop (.trapped p text)
  | .abort p (.propagate slots) =>
    -- The interrupted expression can have arguments and pending places
    -- below its payload. No operand from it belongs in the return tuple.
    let prior ← slots.mapM (fun slot => f.cells.lookup slot)
    let ended := {next with stack := prior ++ [.flag false], returning := true}
    return .advance p none ⟨ended,s.saved⟩
  | .arrange ps => return quiet (← Parallel.arrange ps f.stack)
  | .discard =>
    let _::vs := f.stack | none
    return quiet vs
  | .patch p slot field =>
    let v::vs := f.stack | none
    -- A field address refers to the slot. Read the record at commit,
    -- preserving any changes installed by earlier overlapping writes.
    let some (.record raw) := f.cells.lookup slot | none
    let bits ← insertField raw.bits (field,v)
    let updated := next.write slot (.record {raw with bits})
    return .advance p none ⟨{updated with stack := vs},s.saved⟩
  | .bind p name =>
    let v::vs := f.stack | none
    return .advance p none ⟨{next.write name v with stack := vs},s.saved⟩
  | .create p slot count =>
    let zeros : Value := ⟨"[]int",List.replicate (count*8) 0,[]⟩
    return .allocate p slot.2.1 slot.2.1 zeros fun w =>
      inject [.push (.view w),.bind slot slot] f.stack
  | .gather p op =>
    Gather.perform p op (f.cells.lookup p) f.stack continueWith
      (fun rows vs => ⟨{next.write p (.batch rows) with stack := vs},s.saved⟩)
  | .series p op => Series.enter p inject op f.stack
  | .scan p cursor phase => Series.scan p inject cursor phase f.stack
  | .measure =>
    let .view w::vs := f.stack | none
    return quiet (.number (BitVec.ofNat 64 (w.size / 8))::vs)
  | .pick p form policy =>
    let .view w::vs := f.stack.drop form.arity | none
    let bounds ← (f.stack.take form.arity).reverse.mapM fun v =>
      match v with
      | .number x => some x.toInt
      | _ => none
    let some selected := checkedWindow policy.native w form bounds | return .stop (.trapped p "bounds")
    return quiet (.view selected::vs)
  | .view _ =>
    let .view w::vs := f.stack | none
    return quiet (.view (← w.project 0 w.size w.mutable)::vs)
  | .load p =>
    let .view w::vs := f.stack | none
    if w.size < 8 then return .stop (.trapped p "bounds")
    return .load p w 0 8 "int" fun v => continueWith (.number (Pilot.decode v)::vs)
  | .store p =>
    let .number x::.view w::vs := f.stack | none
    if w.size < 8 then return .stop (.trapped p "bounds")
    return .store p w 0 (Pilot.encode x) (continueWith vs)
  | .format (.literal _) => return quiet f.stack
  | .format (.finish p count _) =>
    guard (count ≤ f.stack.length)
    let parts ← (f.stack.take count).reverse.mapM chunk
    let output : Value := ⟨"string",parts.flatten,[]⟩
    return .allocate p p.2.1 p.2.1 output fun w =>
      continueWith (.textOwner w :: f.stack.drop count)
  | .format (.field p q spec) =>
    let .number width::v::vs := f.stack | none
    if width.toInt < 0 then return .stop (.trapped q "width")
    if let .textOwner w := v then
      return .load p w 0 w.size "string" fun data =>
        inject [k] (.number width :: .record data :: vs)
    let bytes ← Interpolation.render spec width.toNat (← scalarField v)
    return quiet (textChunk bytes :: vs)
  | .format (.length _) =>
    let v::vs := f.stack | none
    let n ← match v with
      | .textOwner w => some w.size
      | _ => List.length <$> chunk v
    return quiet (.number (BitVec.ofNat 64 n)::vs)
  | .free p slot later =>
    if later then
      let after := {next with scopes := ⟨tail,(p,slot)::pending⟩::outer}
      return .advance none none ⟨after,s.saved⟩
    releaseValue p (← f.cells.lookup slot) (continueWith f.stack)
  | .showInt p =>
    match f.stack with
    | .textOwner w::vs =>
      return .load p w 0 w.size "string" fun data => inject [k] (.record data::vs)
    | .number x::vs => return .advance p (Blocks.newline x) (continueWith vs)
    | .record v::vs =>
      guard (v.ty == "string" && v.references.isEmpty)
      return .advance p (some (.io "stdout" (v.bits ++ [10]))) (continueWith vs)
    | _ => none
  | .branch p yes no =>
    let .flag b::vs := f.stack | none
    return .advance p none (nest (if b then yes else no) vs)
  | .loop p cond body =>
    return .advance none none (inject (cond ++ [.again p cond body]) f.stack)
  | .again p cond body =>
    let .flag b::vs := f.stack | none
    if !b then return .advance p none (continueWith vs)
    let contexts := (⟨body,[]⟩ : Scope)::⟨.loop p cond body::tail,pending⟩::outer
    return .advance p none ⟨{next with scopes := contexts,stack := vs},s.saved⟩
  | .leave p => return .advance p none ⟨{next with returning := true},s.saved⟩

def next? (fs : Package) (s : State) : Option (Instruction State) :=
  match s.frame.scopes with
  | [] => resume s.frame s.saved
  | current::outer =>
    match s.frame.returning,current.todo with
    | false,k::tail => advance s k tail current.cleanup outer fs
    | _,_ =>
      match current.cleanup with
      | [] => some (.advance none none ⟨{s.frame with scopes := outer},s.saved⟩)
      | (p,slot)::rest => do
        releaseValue p (← s.frame.cells.lookup slot) ⟨{s.frame with scopes := ⟨[],rest⟩::outer},s.saved⟩

def step (fs : Package) (s : State) : Instruction State :=
  (next? fs s).getD (.stop (.failed "ill-typed source activation"))

def machine (fs : Package) : Flow.Machine where
  Control := State
  pointerBytes := 8
  positive := by decide
  start := enter fs
  next s _ := step fs s

def run (fs : Package) : Flow.Runtime :=
  let signatures := (fs.filter fun (_,f) => !privateDefault f.head.symbol).map fun (_,f) =>
    (f.head.symbol,"proc",f.head.params.map (·.2.ty.native),f.head.results.map Ty.native)
  ⟨machine fs,⟨["main"],[],signatures,[]⟩,fun _ _ => True⟩

end Production.Standard.Calls
