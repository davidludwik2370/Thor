import P3GeneralScalars
import P3GeneralExtrema
import P3GeneralNumeric
import P3GeneralPromotion
import P3GeneralNumericText
import P3GeneralTargets
import P3GeneralGrow
import P3GeneralNested
import P3GeneralSpread
import P3GatherRuntime

/- A concrete interpretation for resolved scalar operations. These
   operations use the shared value, layout, index, arithmetic and memory
   definitions. No subexpression syntax is available to a primitive. -/
namespace Production.Standard.General.Resolved.Core
open PartC Control
set_option autoImplicit false

inductive Operation where
  | exactOp (op : Big.Op)
  | dynamic (op : Grow.Op)
  | scalar (op : Scalars.Op)
  | runtimeBarrier
  | ascribe (ty : Abi)
  | construct (count : Nat) (element : Abi)
  | initialize (ty : Abi)
  | element (native : Bool)
  | localArray
  | readOnlyInts (instanceKey : List (String × Value)) (contents : List (BitVec 64))
  | passArray
  | receiveArray
  | parameterItem (native : Bool)
  | view
  | protect
  | observe (native : Bool)
  | concatenate
  | membership
  | literalSpan (element : Abi)
  | extreme (high pair : Bool) (element : Abi) (parts : List Collection.Spread)
  | copyView
  -- Registering lexical cleanup changes neither the value nor the
  -- capabilities of the operand. Keep the marker for escape checking.
  | scopedOwner
  | makeView
  | makeRows (level : Nat)
  | literalRows (level : Nat)
  | cloneView
  | sumView
  | sortedView
  | parseSigned (pair : Bool)
  | reverseView
  | integerSet
  | spread (dest : Calls.Gather.Shape)
  | lookupKey
  | sequenceView
  | floatRoot | floatDivide | floatNeg | floatInteger | floatCast (fmt : Floating.Width)
  | binary (op : Calls.Op)
  | arithmetic (op : Calls.Arithmetic.Op) (layout : Option Calls.Arithmetic.Format)
  | remainder (divisor : BitVec 64)
  | negate
  | record (shape : Calls.Shape) (fields : List Calls.Field)
  | seal (shapes : List Calls.Shape)
  | replaceView (path : List Calls.Field)
  | field (field : Calls.Field) (locked : Bool)
  | disposeField (field : Calls.Field)
  | promoteFields (shapes : List Calls.Shape) (shape : Calls.Shape)
  | fieldPlace (field : Calls.Field)
  | packField (ty : Abi)
  | readField (ty : Abi)
  | slotField (ty : Abi)
  | present (shapes : List Calls.Shape) (types : InlineScalar.Table) (ty : Abi)
  | length
  | subscript (native : Bool) (form : Calls.Subscript)
  | address
  | dereference
  | scalarCell (ty : Abi)
  | localCell (ty : Calls.Ty)
  | localCallback (a : Calls.Arrow) (targets : List Callee)
  | load
  -- End the lifetime of a compiler-created slot. Only frame cells
  -- can retire here. A source delete uses the allocator-facing release.
  | retire
  | release
  | renderField (widthAt : Site) (spec : Interpolation.Spec)
  | buildText
  | cloneText
  | printText
  | affix (atEnd : Bool)
  | println

abbrev Expr := Tree Item Operation

def result (d : Option Calls.Datum) : Code :=
  match d with
  | some x => values [.data x]
  | none => malformed "operand type"

def store (p : Site) (dst src : Item) : Code :=
  match dst,src with
  | .discard,_ => skip
  | .rowSlot level w,v => Nested.store p level w v
  | .scalarSlot rep w,x =>
    match Scalars.image rep x with
    | some raw => .action (.store p w 0 raw skip)
    | none => malformed "scalar store"
  | .bufferSlot slot,.buffer w n => Grow.save p slot w n skip
  | .bigSlot k w,.big v =>
    if v.kind == k then Big.replace p w v skip else malformed "numeric assignment kind"
  | .backing w,.array xs => Fixed.overwrite p w xs
  | .callbackSlot ts w,.callback key =>
    match Targets.encode ts key with
    | some raw => .action (.store p w 0 raw skip)
    | none => malformed "callback not in signature table"
  | .cell ty w,.data d => Text.prepare p ty d fun value =>
    match Rights.encode value with
    | some raw =>
      if raw.ty == ty.native && raw.bits.length == w.size then
        .action (.store p w 0 raw skip)
      else malformed "store type"
    | none => malformed "unrepresentable value"
  | _,_ => malformed "assignment destination"

def readCell (p : Site) (ty : Calls.Ty) (w : Window) : Code :=
  .action (.load p w 0 w.size ty.native (fun raw =>
    result (if ty == .info .text then Rights.localString w raw else Records.decode ty raw)))

def payload : Item → Option Calls.Datum
  | .data d => some d
  | _ => none

def endpoint : Item → Option Int
  | .data (.number x) => some x.toInt
  | _ => none

-- Key lookup is a read of the original table. It never consults a cached
-- copy in the header. Missing integer entries have the zero value, while
-- membership still distinguishes a present entry with payload zero.
def queryKey (p : Site) (kind : Calls.Gather.Header) (w : Window)
    (key : BitVec 64) (membership : Bool) : Code :=
  let done := fun (rows : Calls.Gather.Rows) =>
    values [Item.data (Calls.Gather.search (rows.lookup key) membership)]
  match Calls.Gather.readAll p (some kind) w done with
  | some action => .action action
  | none => malformed "table layout"

def tableRow (kind : Calls.Gather.Header) : Item → Option (BitVec 64 × BitVec 64)
  | .array [key,v] => do
    guard (kind == .pairs)
    return (← Fixed.word key, ← Fixed.word v)
  | x => do
    guard (kind != .pairs)
    return (← Fixed.word x,0)

def storageImage (dest : Calls.Gather.Shape) (items : List Item) : Option Value := do
  match dest with
  | none => Fixed.pack items
  | some k =>
    let rows ← items.mapM (tableRow k)
    return Calls.Gather.image dest (Calls.Gather.appendRows dest [] rows)

def finishRows (p : Site) (dest : Calls.Gather.Shape) (items : List Item) : Code :=
  match (Spread.combine dest items).bind (storageImage dest) with
  | some raw =>
    if raw.bits.length < 2^63 then
      .fresh fun slot => .action (.allocate p slot 0 raw fun w =>
        values [match dest with
          | none => .data (.view w)
          | some kind => .table kind w])
    else trap p "Comprehension allocation failed"
  | none => malformed "comprehension element"

def primitive (p : Site) : Operation → List Item → Code
  | .address,[.cell ty w] =>
    -- Taking an address does not read or copy the pointee. Strip the
    -- release ticket even when the place spans the whole allocation.
    match w.project 0 w.size true with
    | some part => values [.pointer ty part]
    | none => malformed "address of a protected place"
  | .dereference,[.pointer ty w] => values [.cell ty w]
  | .scalar op,args =>
    match Scalars.result op args with
    | some v => values [v]
    | none => .action (.opaque p none (malformed "outside scalar conversion or arithmetic"))
  | .makeRows n,[.data (.number count)] => Nested.make p n count.toInt
  | .literalRows n,xs => Nested.literal p n xs
  | .scopedOwner,[.rows n w] => values [.rows n w]
  | .protect,[.rows n w] => values [.rows n (Fixed.protect w)]
  | .view,[.rows n w] => values [.rows n (Fixed.borrow w)]
  | .length,[.rows _ w] => Grow.number (w.size / 16)
  | .load,[.rowSlot level slot] => Nested.load p level slot
  | .subscript native form,.rows n w::args =>
    match args.mapM endpoint with
    | some keys => Nested.index p native form n w keys
    | none => malformed "row index type"
  | .release,[.rows _ w] | .retire,[.rows _ w] =>
    if w = Grow.nil then skip else .action (.release p w skip)
  | .dynamic op,args => Grow.run p op args
  | .load,[.bufferSlot slot] => Grow.load p slot
  | .retire,[.scalarSlot _ w] | .retire,[.bufferSlot w] | .retire,[.bigSlot _ w] | .retire,[.callbackSlot _ w]
  | .retire,[.table _ w] | .retire,[.backing w] | .retire,[.cell _ w] =>
    .action (.release p w skip)
  | .release,[.bufferSlot slot] => .action (.release p slot skip)
  | .release,[.buffer w _] => if w = Grow.nil then skip else .action (.release p w skip)
  | .length,[.buffer _ n] => Grow.number n
  | .exactOp op,args => Big.apply p op args
  | .load,[.bigSlot k slot] => Big.load p k slot
  | .release,[.bigSlot _ slot] => .action (.release p slot skip)
  | .runtimeBarrier,vs => values vs
  | .ascribe _,[x] => values [x]
  | .literalSpan _,items => values [.array items]
  | .length,[.array items] => Grow.number items.length
  | .extreme high pair elem parts,items => Extrema.fold p high pair elem parts items none
  | .binary op,[.nativeWord _ a,.nativeWord _ b] =>
    result ((Extrema.compareWords op a b).map Calls.Datum.flag)
  | .construct n _,items =>
    if items.length = n then values [.array items] else malformed "array extent"
  | .initialize ty,[] =>
    match Fixed.zero ty with
    | some v => values [v]
    | none => malformed "zero initializer"
  | .element native,[.array items,.data (.number i)] =>
    match Fixed.element items native i.toInt with
    | some v => values [v]
    | none => trap p "bounds"
  | .concatenate,[.array xs,.array ys] => values [.array (xs ++ ys)]
  | .localArray,[.array items] => Fixed.create p items
  | .readOnlyInts key words,[] =>
    let raw : Value := ⟨"int-array",words.flatMap (fun x => (Pilot.encode x).bits),[]⟩
    .readOnly (p,key) raw fun w => values [.data (.view w)]
  -- Indirect ABI transport still passes a value. Capture the contents
  -- while evaluating this operand, before later arguments or callee writes.
  | .passArray,[.backing w] => Fixed.snapshot p w (fun v => values [v])
  | .passArray,[.array xs] | .receiveArray,[.array xs] => values [.array xs]
  | .receiveArray,[.backing w] => Fixed.snapshot p w (fun v => values [v])
  | .parameterItem native,[.backing w,.data (.number i)] =>
    match Calls.checkedWindow native w .item [i.toInt] with
    | some v => readCell p .int v
    | none => trap p "bounds"
  | .parameterItem native,[.array xs,.data (.number i)] =>
    match Fixed.element xs native i.toInt with
    | some v => values [v]
    | none => trap p "bounds"
  | .view,[.backing w] => values [.data (.view (Fixed.borrow w))]
  | .load,[.backing w] => Fixed.snapshot p w (fun v => values [v])
  | .binary op,[.data x,.data y] =>
    Text.inspect p x fun a => Text.inspect p y fun b => result (Search.compare op a b)
  | .floatInteger,[.floating x] =>
    realResult p ((truncateWord x.signed).map (fun n => Item.data (.number n)))
  | .floatNeg,[.floating x] => values [.floating x.flipped]
  | .floatRoot,[.floating x] => realResult p ((Floating.root x).map Item.floating)
  | .floatDivide,[.floating x,.floating y] => realResult p ((Floating.quotient x y).map Item.floating)
  | .floatCast fmt,[.nativeWord _ n] =>
    realResult p ((Floating.make (Rat.ofInt n) false fmt).map Item.floating)
  | .floatCast fmt,[.floating x] => realResult p ((Floating.cast fmt x).map Item.floating)
  | .floatCast fmt,[.data (.number n)] =>
    realResult p ((Floating.make (Rat.ofInt n.toInt) false fmt).map Item.floating)
  | .binary op,[.floating x,.floating y] => realResult p (realBinary op x y)
  | .binary .eq,[.backing w,.array ys] => Search.compareStored p Search.bit w ys
  | .binary .ne,[.backing w,.array ys] => Search.compareStored p (fun b => Search.bit (!b)) w ys
  | .binary .eq,[.array xs,.array ys] => Search.equalItems p Search.bit xs ys
  | .binary .ne,[.array xs,.array ys] => Search.equalItems p (fun b => Search.bit (!b)) xs ys
  | .sequenceView,[.table .growing w] => values [.data (.view (Fixed.protect w))]
  -- The empty literal has no backing. Nonempty literals first evaluate
  -- the keys left to right, then use the same insertion rule as a set
  -- comprehension. Repeated keys never skip evaluation of an operand.
  | .spread dest,items => Spread.run p dest items
  | .integerSet,[] => values [.table .keys Grow.nil]
  | .integerSet,items => finishRows p (some .keys) items
  | .lookupKey,[.table .pairs w,.data (.number key)] => queryKey p .pairs w key false
  | .membership,[.data (.number key),.table k w] =>
    if k == .growing then Search.window p (.number key) w 0 (w.size / 8)
    else queryKey p k w key true
  | .membership,[.data needle,container] => Search.lookup p needle container
  | .arithmetic op layout,[.data x,.data y] =>
    match Calls.calculate op layout x y with
    | some v => values [.data v]
    | none => if op == .power then trap p "negative integer exponent" else malformed "arithmetic"
  | .remainder divisor,[.data (.number n)] =>
    if divisor == 0 then malformed "zero remainder divisor"
    else values [.data (.number (BitVec.ofInt 64 (n.toInt.tmod divisor.toInt)))]
  | .negate,[.data (.flag b)] => values [.data (.flag (!b))]
  | .record shape fields,args =>
    Big.record p shape fields args
  | .promoteFields shapes shape,[.data (.record v)] =>
    match Promotion.layout {records := shapes} (shapes.length+1) shape with
    | some ss => Promotion.deliver p v [] ss
    | none => malformed "pure result layout"
  | .seal _,[v] => values [v]
  | .replaceView path,[.cell (.record shape) w,.data (.view v)] =>
    match Records.slot shape path,Rights.encode (.view v) with
    | some offset,some raw =>
      if w.size == shape.layout.width && v.mutable then
        .action (.store p w offset raw (values [.cell (.record shape) w]))
      else malformed "record replacement"
    | _,_ => malformed "record replacement"
  | .field f lock,[.data (.record r)] =>
    if let some k := Records.embedded f.ty then Big.component p r f k else
    match Records.project r f with
    | some (.view w) => values [.data (.view (if lock then Fixed.protect w else w))]
    | other => result other
  | .disposeField f,[.data (.record r)] =>
    if f.offset + f.ty.width ≤ r.bits.length then
      Rights.dispose p f.ty (bytesAt 8 r f.offset f.ty.width f.ty.native)
    else malformed "field outside aggregate"
  | .fieldPlace f,[.cell (.record shape) w] =>
    match Records.location shape f w with
    | some v =>
      if let some k := Records.embedded f.ty then Big.place k v else values [.cell f.ty v]
    | none => malformed "record member"
  | .packField ty,[v] =>
    match InlineScalar.pack ty v with
    | some x => values [x]
    | none => malformed "scalar record initializer"
  | .readField ty,[.data (.record raw)] =>
    match InlineScalar.unpack ty raw with
    | some x => values [x]
    | none => malformed "scalar record read"
  | .slotField ty,[.cell field w] =>
    match ty.reprOf with
    | some r => if InlineScalar.carrier ty == some field && w.size == Scalars.bytes r
      then values [.scalarSlot r w] else malformed "scalar field width"
    | none => malformed "scalar field type"
  | .present shapes types ty,[v] => Records.display p shapes types ty v
  | .length,[.table kind w] =>
    values [.data (.number (BitVec.ofNat 64 (w.size / Calls.Gather.width (some kind))))]
  | .length,[.data (.textOwner w)] => values [.data (.number (BitVec.ofNat 64 w.size))]
  | .length,[.data (.record raw)] =>
    if raw.ty == "string" then values [.data (.number (BitVec.ofNat 64 raw.bits.length))]
    else malformed "length of record"
  | .copyView,[.data (.view dst),.data (.view src)] =>
    Sequence.move p 8 dst src Sequence.copied
  | .scopedOwner,[.bufferSlot w] => values [.bufferSlot w]
  | .scopedOwner,[.data (.view w)] => values [.data (.view w)]
  | .makeView,[.data (.number n)] => Sequence.make p n.toInt
  | .cloneView,[.data (.view src)] => Sequence.clone p src
  | .sortedView,[.data (.view w)] => Sequence.sorted p w
  | .parseSigned pair,[.data v,.data (.number base)] => Sequence.parseText p pair v base.toInt
  | .sumView,[.data (.view w)] => Sequence.total p w 0 (w.size/8) 0
  | .reverseView,[.data (.view w)] => Sequence.mirror p w (w.size/8) 0 (w.size/8/2)
  | .length,[.data (.view w)] => values [.data (.number (BitVec.ofNat 64 (w.size / 8)))]
  | .protect,[.data (.view w)] => values [.data (.view (Fixed.protect w))]
  | .observe native,[.data (.view w),.data (.number i)] =>
    match Calls.checkedWindow native w .item [i.toInt] with
    | some v => readCell p .int v
    | none => trap p "bounds"
  | .subscript native form,.data (.view w)::args =>
    match args.mapM endpoint with
    | none => malformed "index type"
    | some keys =>
      match Calls.checkedWindow native w form keys with
      | none => trap p "bounds"
      | some selected => match form with
        | .item => values [.cell .int selected]
        | .range .. => values [.data (.view selected)]
  | .localCallback _ ts,[.callback k] =>
    match Targets.encode ts k with
    | some raw => .fresh fun n =>
        .action (.allocate p n 0 raw (fun w => values [.callbackSlot ts w]))
    | none => malformed "callback initializer"
  | .load,[.callbackSlot ts w] =>
    .action (.load p w 0 w.size "callback" fun raw =>
      match Targets.decode ts raw with
      | some k => values [.callback k]
      | none => malformed "callback storage")
  | .scalarCell t,[x] =>
    match t.reprOf with
    | some rep =>
      match Scalars.image rep x with
      | some raw => .fresh fun n =>
        .action (.allocate p n 0 raw (fun w => values [.scalarSlot rep w]))
      | none => malformed "scalar initializer"
    | none => malformed "scalar slot type"
  | .load,[.scalarSlot rep w] =>
    .action (.load p w 0 w.size (Scalars.tag rep) fun raw =>
      match Scalars.recover rep raw with
      | some v => values [v]
      | none => malformed "scalar storage")
  | .localCell ty,[.data d] => Text.prepare p ty d fun value =>
    match Rights.encode value with
    | some raw =>
      if raw.ty == ty.native then
        .fresh fun n => .action (.allocate p n 0 raw (fun w => values [.cell ty w]))
      else malformed "initializer type"
    | none => malformed "unrepresentable initializer"
  | .load,[.cell ty w] => readCell p ty w
  -- Only the nil header lacks storage. An empty subview of a real
  -- backing does not acquire the right to release that backing.
  | .release,[.data (.view w)] =>
    if w.base = ⟨0,0,0⟩ ∧ w.size = 0 ∧ w.owner = none then skip
    else .action (.release p w skip)
  -- A delete acts on the current header, not on its lexical slot.
  -- A projected field still borrows when read.
  | .release,[.cell (.info .text) slot] =>
    .action (.load p slot 0 slot.size "string" (Rights.dispose p (.info .text)))
  | .release,[.table .keys w] =>
    if w = Grow.nil then skip else .action (.release p w skip)
  | .release,[.callbackSlot _ w]
  | .release,[.table _ w] | .release,[.backing w] | .release,[.cell _ w] | .release,[.data (.textOwner w)] =>
    .action (.release p w skip)
  | .renderField q spec,[v,w] => Text.withWidth p q spec v w
  | .cloneText,[.data v] => Text.inspect p v fun d =>
    if Calls.chunk d == some [] then values [.data d] else Text.join p [.data d]
  | .scopedOwner,[.data (.textOwner w)] => values [.data (.textOwner w)]
  | .scopedOwner,[.data (.record r)] =>
    if Calls.chunk (.record r) == some [] then values [.data (.record r)]
    else malformed "cannot own borrowed text"
  | .release,[.data (.record r)] =>
    if Calls.chunk (.record r) == some [] then skip else malformed "cannot release borrowed text"
  | .buildText,parts => Text.join p parts
  | .printText,[.data text] => Text.emit p text []
  | .affix atEnd,[.data a,.data b] => Text.affix p atEnd a b
  | .println,[.data (.textOwner w)] => Text.print p (.textOwner w)
  | .println,[.data (.record raw)] => Text.print p (.record raw)
  | .println,[.data (.view w)] => Fixed.snapshot p w (Fixed.printValue p)
  | .println,[x] => Fixed.printValue p x
  | .println,args => Text.line p args []
  | _,_ => malformed "operand count or type"

-- Compute the terminal ordinal in mathematical integers. In particular,
-- an inclusive visit of max(int) does not increment a machine integer.
def domain (inclusive : Bool) : List Item → Option (Nat × (Nat → Item))
  | [.data (.number a),.data (.number b)] =>
    let n := (b.toInt - a.toInt + (if inclusive then 1 else 0)).toNat
    some (n,fun i => .data (.number (BitVec.ofInt 64 (a.toInt + i))))
  | _ => none

def operations : Operations Item Operation where
  domain := domain
  finishRows := finishRows
  prim := primitive
  write := store
  truth vs := match vs with | [.data (.flag true)] => true | _ => false
  target vs := match vs with | [.callback k] => k | _ => none

-- A main-context program has no returned values. A nonempty result
-- cannot disappear through an empty encoding. Library entry is separate.
def main (files : List (List (Declaration Item Operation Abi))) (key : Callee) :
    Project Item where
  pointerBytes := 8
  positive := by decide
  table := Linking.table (graph operations files)
  entry
    | .start .. => some (.bind (.call key key.1 []) fun out =>
        if out.isEmpty then skip else malformed "main returned values")
    | .invoke .. => none
  encode _ := []

theorem binary (p : Site) (op : Calls.Op) (a b : Calls.Datum) :
    operations.prim p (.binary op) [.data a,.data b] =
      Text.inspect p a (fun x => Text.inspect p b (fun y => result (Search.compare op x y))) := rfl

theorem binaryPlain (p : Site) (op : Calls.Op) (a b : Calls.Datum)
    (left : ∀ w, a ≠ .textOwner w) (right : ∀ w, b ≠ .textOwner w) :
    operations.prim p (.binary op) [.data a,.data b] = result (Search.compare op a b) := by
  rw [binary]
  have inlineOnly : ∀ (d : Calls.Datum), (∀ w, d ≠ .textOwner w) →
      ∀ k, Text.inspect p d k = k d := by
    intro d h k
    cases d <;> try rfl
    exact False.elim (h _ rfl)
  rw [inlineOnly a left,inlineOnly b right]

theorem stored (p : Site) (ty : Calls.Ty) (w : Window) (d : Calls.Datum)
    (v : Value) (found : Rights.encode d = some v) (type : v.ty = ty.native)
    (width : v.bits.length = w.size) (plain : ty ≠ .info .text) :
    operations.write p (.cell ty w) (.data d) = .action (.store p w 0 v skip) := by
  simp [operations,store,Text.prepare,plain,found,type,width]

theorem item (p : Site) (native : Bool) (a : Window) (x : BitVec 64) :
    operations.prim p (.subscript native .item) [.data (.view a),.data (.number x)] =
      match (intElements a).atIndex native x.toInt with
      | some c => values [.cell .int c.region]
      | none => trap p "bounds" := by
  change (match Calls.checkedWindow native a .item [x.toInt] with
    | none => trap p "bounds"
    | some v => values [Item.cell .int v]) = _
  rw [← intIndex]
  cases (intElements a).atIndex native x.toInt <;> rfl

end Production.Standard.General.Resolved.Core
