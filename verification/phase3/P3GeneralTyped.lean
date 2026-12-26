import P3GeneralFormation

namespace Production.Standard.General.Resolved.Core
open PartC Control Formation
set_option autoImplicit false

abbrev K := Kind Abi
abbrev Returns := List K

-- Resolved fixed-width scalar and []int profile. Reuse the signature
-- data, never evaluate a body to find out which return types it has.
def signature (ds : Files) (key : Callee) :=
  (Linking.resolve (graph operations ds) key).map (fun d => d.header.signature)

def arrow (s : Signature Abi) : Option Calls.Arrow := do
  guard (s.convention = "odin" ∧ s.results.length ≤ 1)
  let args ← s.arguments.mapM fun p => do
    let .base t := p.type | none
    guard (p.permission = .inferred ∧ p.supplied = t.capture ∧ p.variadic = false)
    t.port
  let out ← s.results.mapM fun t => do
    let .base ty := t | none
    ty.port
  let a : Calls.Arrow := ⟨s.pureFn,args,out.head?⟩
  guard a.bound
  return a

def indirectSignature : Abi → Option (Signature Abi)
  | .base (.callback a) =>
    some ⟨a.pureFn,"odin",a.inputs.map (fun x => ⟨.base x.type,.inferred,x.type.capture,false⟩),
      a.result.toList.map (fun r => .base r.type)⟩
  | _ => none

def literalKind (ds : Files) : Item → Option K
  | .nativeWord w i => if w.fits i then some (.value (.nativeWord w)) else none
  | .big n => some (.value (.big n.kind))
  | .floating v => some (.value (.floating v.width))
  | .data (.number _) => some (.value (.base .int))
  | .data (.flag _) => some (.value (.base .bool))
  | .data (.record v) => do
    guard (v.ty == "string" && v.references.isEmpty && v.bits.all (· < 256))
    return .value (.base (.info .text))
  | .discard => some .blank
  | .callback (some key) => do
    let a ← arrow (← signature ds key)
    return .value (.base (.callback a))
  | _ => none

def binaryKind : Calls.Op → Calls.Ty → Option Calls.Ty
  | .eq,.bool | .ne,.bool | .eq,.info .text | .ne,.info .text
  | .lt,.info .text | .le,.info .text | .gt,.info .text | .ge,.info .text => some .bool
  | .add,.int | .sub,.int | .mul,.int => some .int
  | _,.int => some .bool
  | _,_ => none

-- The result type is determined by the operands. Numeric values
-- passed to a procedure cannot be used as owner slots.
def Big.shape : Big.Op → Returns → Option Returns
  | .localValue,[.value (.big k)] => some [.cell (.big k)]
  | .destroy,[.cell (.big _)] => some []
  | .fromInt,[.value (.nativeWord _)]
  | .fromInt,[.value (.base .int)] => some [.value (.big .integer)]
  | .rational,[.value (.big .integer)]
  | .fraction,[.value (.big .integer),.value (.big .integer)] => some [.value (.big .rational)]
  | .parsePair,[.value (.base (.info .text)),.value (.base (.info .text))] =>
    some [.value (.big .rational),.value (.base .bool)]
  | .parse k,[.value (.base (.info .text))] => some [.value (.big k),.value (.base .bool)]
  | .toText,[.value (.big _)] => some [.value (.base (.info .text))]
  | .isZero,[.value (.big _)] => some [.value (.base .bool)]
  | .equal,[.value (.big k),.value (.big j)] => do
    guard (k == j)
    return [.value (.base .bool)]
  | .part name,[.value (.big .rational)] => do
    guard (["numerator","denominator"].contains name)
    return [.value (.big .integer)]
  | .unary op,[.value (.big k)] => do
    guard (["-","+"].contains op || (op == "~" && k == .integer))
    return [.value (.big k)]
  | .binary op,[.value (.big k),.value (.big j)] => do
    guard (k == j)
    if ["==","!=","<",">","<=",">="].contains op then return [.value (.base .bool)]
    guard (["+","-","*","/","%","%%","**"].contains op ||
      (k == .integer && ["<<",">>","&","&~","|","~"].contains op))
    return [.value (.big k)]
  | .setFraction recover,[.cell (.big .rational),.value (.big .integer),.value (.big .integer)] =>
    some (if recover then [.value .bigError] else [])
  | .errorIs _,[.value .bigError] => some [.value (.base .bool)]
  | _,_ => none

def Grow.shape : Grow.Op → Returns → Option Returns
  | .make,args => do
    guard (args.length ≤ 2 && args.all (· == .value (.base .int)))
    return [.value (.dynamicInts false)]
  -- An immutable dynamic array locks its header. Native element
  -- permissions survive both a slice projection and a header copy.
  | .localHeader lock,[.value (.dynamicInts _)] => some [.cell (.dynamicInts lock)]
  | .view lock,[.value (.dynamicInts _)] =>
    some [.value (if lock then .protectedSlice else .base .slice)]
  | .capacity,[.value (.dynamicInts _)] => some [.value (.base .int)]
  | .append false,.cell (.dynamicInts false)::vs => do
    guard (!vs.isEmpty && vs.all (· == .value (.base .int)))
    return [.value (.base .int)]
  | .append true,[.cell (.dynamicInts false),.value (.base .slice)]
  | .append true,[.cell (.dynamicInts false),.value .protectedSlice]
  | .pop,[.cell (.dynamicInts false)] => some [.value (.base .int)]
  | .clear,[.cell (.dynamicInts false)]
  | .resize,[.cell (.dynamicInts false),.value (.base .int)]
  | .reserve,[.cell (.dynamicInts false),.value (.base .int)] => some []
  | _,_ => none

def addressable : Calls.Ty → Bool
  | .int | .bool | .record _ => true
  | _ => false

def primShape : Operation → Returns → Option Returns
  | .address,[.cell (.base t)] =>
    if addressable t then some [.value (.pointer t)] else none
  | .dereference,[.value (.pointer t)] =>
    if addressable t then some [.cell (.base t)] else none
  | .scalar op,args => do
    let ts ← args.mapM fun k => do
      let .value t := k | none
      return t
    return [.value (← Scalars.shape op ts)]
  | .makeRows n,[.value (.base .int)] => some [.value (.rows n false)]
  | .literalRows n,args => do
    guard (args.all (· == .value (Nested.element n false)))
    return [.value (.rows n false)]
  | .view,[.value (.rows n false)] | .scopedOwner,[.value (.rows n false)] =>
    some [.value (.rows n false)]
  | .length,[.value (.rows ..)] => some [.value (.base .int)]
  | .protect,[.value (.rows n _)] => some [.value (.rows n true)]
  | .subscript _ form,.value (.rows n lock)::keys => do
    guard (keys = List.replicate form.arity (.value (.base .int)))
    match form with
    | .item => return [if lock then .value (Nested.element n true) else .cell (Nested.element n false)]
    | .range .. => return [.value (.rows n lock)]
  | .retire,[.value (.rows _ false)] | .release,[.value (.rows _ false)] => some []
  | .dynamic op,args => Grow.shape op args
  | .retire,[.cell _] => some []
  | .release,[.value (.dynamicInts _)] => some []
  | .length,[.value (.dynamicInts _)] => some [.value (.base .int)]
  | .exactOp op,args => Big.shape op args
  | .initialize (.named key rep),[] => some [.value (.named key rep)]
  | .initialize (.nativeWord w),[] => if w.fits 0 then some [.value (.nativeWord w)] else none
  | .initialize (.big k),[] => some [.value (.big k)]
  | .runtimeBarrier,args => do
    guard (args.all fun v => match v with | .value _ => true | _ => false)
    return args
  | .ascribe ty,[.value t] => if t = ty then some [.value ty] else none
  | .literalSpan elem,args => do
    guard (Extrema.orderedType elem && args.all (· == .value elem))
    return [.value (.literalSpan elem)]
  | .length,[.value (.literalSpan _)] => some [.value (.base .int)]
  | .extreme _ pair elem parts,args => do
    let inputs ← args.mapM fun k => do
      let .value t := k | none
      return t
    return valueTypes (← Extrema.resultTypes pair elem parts inputs)
  | .binary op,[.value (.nativeWord w),.value (.nativeWord v)] => do
    guard (w == v && (Extrema.compareWords op 0 0).isSome)
    return [.value (.base .bool)]
  | .construct n elem,args => do
    guard (args.length == n && args.all (· == .value elem))
    return [.value (.fixed n elem)]
  | .initialize (.base (.callback a)),[] => do
    guard a.bound
    return [.value (.base (.callback a))]
  | .initialize (.base .slice),[] => some [.value (.base .slice)]
  | .initialize ty,[] => do
    guard (Fixed.printable ty || Records.includesRecord ty)
    return [.value ty]
  | .remainder divisor,[.value (.base .int)] => do
    guard (divisor != 0)
    return [.value (.base .int)]
  | .element _,[.value (.fixed _ ty),.value (.base .int)] => some [.value ty]
  | .concatenate,[.value (.fixed n t),.value (.fixed m u)] => do
    guard (t = u)
    return [.value (.fixed (n+m) t)]
  | .passArray,[.cell (.fixed n (.base .int))]
  | .passArray,[.value (.fixed n (.base .int))] => some [.value (.indirectInts n)]
  | .receiveArray,[.value (.indirectInts n)] => some [.value (.fixed n (.base .int))]
  | .parameterItem _,[.value (.indirectInts _),.value (.base .int)] => some [.value (.base .int)]
  | .localArray,[.value (.fixed n (.base .int))] => some [.cell (.fixed n (.base .int))]
  | .readOnlyInts ..,[] => some [.value .protectedSlice]
  | .view,[.cell (.fixed _ (.base .int))] => some [.value (.base .slice)]
  | .record shape fields,args => do
    let types ← args.mapM fun k => match k with
      | .value ty => some ty
      | _ => none
    guard (Records.fieldsFit shape fields (types.map Records.physical))
    let locks := (fields.zipWith Records.shifted types).flatten
    return [.value (Records.qualify shape locks)]
  | .promoteFields shapes shape,[.value t] => do
    guard (t == .base (.record shape))
    let ss ← Promotion.layout {records := shapes} (shapes.length+1) shape
    guard (!ss.isEmpty)
    return [.value t]
  | .seal shapes,[.value t] => do
    guard (Records.includesRecord t)
    return [.value (← Records.freeze {records := shapes} t)]
  | .replaceView path,[.cell (.guarded shape locks),.value (.base .slice)] => do
    return [.cell (← Records.afterStore shape locks path)]
  | .field f lock,[.value t] => do
    let (shape,locks) ← Records.split t
    let ty := Records.readPart locks f
    guard (Records.member shape f && lock == (ty == .protectedSlice))
    return [.value ty]
  | .disposeField f,[.value t] => do
    let (shape,locks) ← Records.split t
    guard (Records.member shape f && (f.ty == .slice || f.ty == .info .text) &&
      Records.readPart locks f != .protectedSlice)
    return []
  | .fieldPlace f,[.cell t] => do
    let (shape,locks) ← Records.split t
    guard (Records.member shape f)
    -- A projected cell never grants mutable access to protected data.
    let ty := Records.readPart locks f
    guard (ty != .protectedSlice)
    return [.cell ty]
  | .packField t,[.value src] => do
    guard (src == t)
    return [.value (.base (← InlineScalar.carrier t))]
  | .readField t,[.value (.base f)] => do
    guard (InlineScalar.carrier t == some f)
    return [.value t]
  | .slotField t,[.cell (.base f)] => do
    guard (InlineScalar.carrier t == some f)
    return [.cell t]
  | .present _ _ ty,[.value t] => do
    guard (ty == t && Records.includesRecord ty)
    return []
  | .spread dest,[] => some [.value (.contribution dest)]
  | .spread dest,[.value t] => do return [.value (← Spread.result dest t)]
  | .integerSet,keys => do
    guard (keys.all (· == .value (.base .int)))
    return [.value (.base (.table .keys))]
  | .lookupKey,[.value (.base (.table .pairs)),.value (.base .int)] => some [.value (.base .int)]
  | .sequenceView,[.value (.base (.table .growing))] => some [.value .protectedSlice]
  | .length,[.value (.base (.table _))] => some [.value (.base .int)]
  | .membership,[.value (.base .int),.value (.base (.table _))] => some [.value (.base .bool)]
  | .membership,[.value t,.value (.fixed _ el)] => do
    guard (t == el && Search.comparable t)
    return [.value (.base .bool)]
  | .membership,[.value (.base .int),.value (.base .slice)]
  | .membership,[.value (.base .int),.value .protectedSlice] => some [.value (.base .bool)]
  | .floatInteger,[.value (.floating _)] => some [.value (.base .int)]
  | .floatNeg,[.value (.floating w)] | .floatRoot,[.value (.floating w)]
  | .floatCast w,[.value (.nativeWord _)] | .floatCast w,[.value (.floating _)] | .floatCast w,[.value (.base .int)] =>
    some [.value (.floating w)]
  | .floatDivide,[.value (.floating w),.value (.floating v)] => do
    guard (w == v)
    return [.value (.floating w)]
  | .binary op,[.value (.floating w),.value (.floating v)] => do
    guard (w == v)
    return [.value (match op with
      | .add | .sub | .mul => .floating w
      | _ => .base .bool)]
  | .binary op,[.cell (.fixed n (.base .int)),.value (.fixed m (.base .int))]
  | .binary op,[.value (.indirectInts n),.value (.fixed m (.base .int))] => do
    guard ((op == .eq || op == .ne) && n == m)
    return [.value (.base .bool)]
  | .binary .eq,[.value (.fixed n a),.value (.fixed m b)]
  | .binary .ne,[.value (.fixed n a),.value (.fixed m b)] => do
    guard (n == m && a == b && Search.structural a)
    return [.value (.base .bool)]
  | .binary op,[.value (.base x),.value (.base y)] => do
    guard (x = y)
    return [.value (.base (← binaryKind op x))]
  | .arithmetic _ none,[.value (.base .int),.value (.base .int)] => some [.value (.base .int)]
  | .negate,[.value (.base .bool)] => some [.value (.base .bool)]
  | .protect,[.value (.base .slice)] | .protect,[.value .protectedSlice] =>
    some [.value .protectedSlice]
  | .observe _,[.value .protectedSlice,.value (.base .int)] => some [.value (.base .int)]
  | .subscript _ (.range lo hi),.value .protectedSlice::keys => do
    guard (keys = List.replicate (lo.toNat + hi.toNat) (.value (.base .int)))
    return [.value .protectedSlice]
  | .length,[.value (.base (.info .text))] | .length,[.value .protectedSlice] => some [.value (.base .int)]
  | .length,[.value (.base .slice)] => some [.value (.base .int)]
  | .subscript _ form,.value (.base .slice)::keys => do
    guard (keys = List.replicate form.arity (.value (.base .int)))
    return [match form with | .item => .cell (.base .int) | .range .. => .value (.base .slice)]
  | .localCallback a _,[.value (.base (.callback v))] => do
    guard (a.bound && a == v)
    return [.cell (.base (.callback a))]
  | .scalarCell t,[.value v] => do
    guard (t == v && t.reprOf.isSome)
    return [.cell t]
  | .localCell (.record s),[.value (.guarded t locks)] => do
    guard (s == t)
    return [.cell (.guarded t locks)]
  | .localCell t,[.value (.base v)] => do
    guard (t = v ∧ Records.supported t)
    return [.cell (.base t)]
  | .copyView,[.value (.base .slice),.value (.base .slice)]
  | .copyView,[.value (.base .slice),.value .protectedSlice] =>
    some [.value (.base .int)]
  | .scopedOwner,[.cell (.dynamicInts lock)] => some [.cell (.dynamicInts lock)]
  | .scopedOwner,[.value (.base .slice)] => some [.value (.base .slice)]
  | .makeView,[.value (.base .int)] => some [.value (.base .slice)]
  | .parseSigned pair,[.value (.base (.info .text)),.value (.base .int)] =>
    some (.value (.base .int) :: if pair then [.value (.base .bool)] else [])
  | .sortedView,[.value (.base .slice)] | .sortedView,[.value .protectedSlice]
  | .cloneView,[.value (.base .slice)] | .cloneView,[.value .protectedSlice] =>
    some [.value (.base .slice)]
  | .sumView,[.value (.base .slice)] | .sumView,[.value .protectedSlice] =>
    some [.value (.base .int)]
  | .reverseView,[.value (.base .slice)] => some []
  | .load,[.cell (.dynamicInts _)] => some [.value (.dynamicInts false)]
  | .load,[.cell t] => some [.value t]
  | .release,[.value (.base (.table _))] | .release,[.cell _] | .release,[.value (.base .slice)]
  | .release,[.value (.base (.info .text))] => some []
  | .renderField _ spec,[.value t,.value w] => do
    guard (Text.accepts t spec && Text.canSize w)
    return [.value (.base (.info .text))]
  | .cloneText,[.value (.base (.info .text))]
  | .scopedOwner,[.value (.base (.info .text))] => some [.value (.base (.info .text))]
  | .buildText,parts => do
    guard (parts.all (· == .value (.base (.info .text))))
    return [.value (.base (.info .text))]
  | .printText,[.value (.base (.info .text))] => some []
  | .affix _,[.value (.base (.info .text)),.value (.base (.info .text))] =>
    some [.value (.base .bool)]
  | .println,[.value .protectedSlice] | .println,[.value (.base .slice)] => some []
  | .println,[.value t] => if Fixed.printable t then some [] else none
  | .println,args => do
    guard (args.length > 1)
    guard (args.all (fun k => match k with
      | .value .protectedSlice | .value (.base .slice) => true
      | .value t => Fixed.printable t
      | _ => false))
    return []
  | _,_ => none

def collectionType (dest : Calls.Gather.Shape) (el : Abi) : Option Abi := do
  let required := if dest == some .pairs then Abi.fixed 2 (.base .int) else Abi.base .int
  guard (el == required || el == .contribution dest)
  return .base (Calls.Gather.result dest)

def schema (ds : Files) : Schema Item Operation Abi :=
  ⟨.base .bool,.base .int,collectionType,literalKind ds,primShape,signature ds,indirectSignature⟩

def layout (h : Linking.Head Abi) : Formation.Context Abi where
  names := h.inputs.map fun f => ((f.binder,h.key.2),.value f.param.type)
  results := valueTypes h.signature.results

def shapeCheck (ds : Files) (d : Decl) : Bool :=
  let c := layout d.head
  decide (c.names.map Prod.fst).Nodup &&
    match infer (schema ds) c d.body with
    | some .exits => true
    | some (.normal []) => c.results.isEmpty
    | _ => false

-- This checks arity and operand kinds on a connected resolved project,
-- not purity, lifetime, visibility, definite assignment or provenance.
def formed (ds : Files) (entry : Callee) : Bool :=
  connected ds entry &&
    (signature ds entry).any (fun s =>
      !s.pureFn && s.arguments.isEmpty && s.results.isEmpty && s.convention == "odin") &&
    ds.flatten.all (shapeCheck ds)

theorem checkedBody {ds entry} (ok : formed ds entry) {d} (mem : d ∈ ds.flatten) :
    shapeCheck ds d := by
  simp only [formed,Bool.and_eq_true,List.all_eq_true] at ok
  exact ok.2 d mem

theorem callSite {ds : Files} {c : Formation.Context Abi} {site key args out}
    (ok : infer (schema ds) c (.direct site key args) = some out) :
    ∃ s, signature ds key = some s ∧
      pack (schema ds) c args = some (valueTypes (s.arguments.map Parameter.type)) ∧
      out = .normal (valueTypes s.results) := by
  rw [infer] at ok
  obtain ⟨s,sig,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨args',got,exactCall⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨inTypes,outTypes⟩ := exactArguments exactCall
  exact ⟨s,sig,by rw [got,inTypes],outTypes⟩

theorem retained {s : Schema Item Operation Abi} {c : Formation.Context Abi}
    {test yes no out} (ok : infer s c (.conditional test yes no) = some out) :
    ∃ a b, infer s c yes = some a ∧ infer s c no = some b ∧ merge a b = some out := by
  rw [infer] at ok
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨a,left,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨b,right,h⟩ := Option.bind_eq_some_iff.mp rest
  exact ⟨a,b,left,right,h⟩

end Production.Standard.General.Resolved.Core
