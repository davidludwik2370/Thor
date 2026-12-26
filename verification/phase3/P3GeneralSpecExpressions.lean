import P3GeneralSpecApplications
import P3GeneralStorage
import P3GeneralSourceSets

namespace Production.Standard.General.Spec.Calculus
open PartC Control Source Contexts
set_option autoImplicit false

-- Native representations and single primitive operations. The source
-- rule selects operands, evaluation, arithmetic family and result type.
-- The adapter knows no child computations or source control flow.
structure Scalars where
  facts : Operators.Facts
  bits : (k : Integer) → Value → BitVec (k.remaining+1)
  word : (k : Integer) → BitVec (k.remaining+1) → Value
  roundTrip : ∀ k x, bits k (word k x) = x
  arithmetic : Site → String → Ground → List Value → Code
  mathPow : Ground → Value → Value → Value
  exact : Raw.ScalarOp.OperationAt → List Value → Code
  fields : Operators.Layout → Value → List Value
  build : Operators.Layout → List Value → Value
  integer : Value → Int
  bytes : Value → List UInt8
  literal : Ground → List Value → Value
  contents : Ground → Value → List Value
  text : Ground → List UInt8 → Value
  raw : Ground → Value → Option General.Sequence
  view : Ground → General.Sequence → Value
  address : Ground → General.Sequence → Value
  invalid : Site → Code
  cells : Ground → Value → List Code
  containsKey : Ground → Value → Value → Code
  keyAllowed : Ground → Prop
  ordered : Ground → Prop

def Input.hint (i : Input) : Option Ground :=
  match i.want.positions with
  | [⟨.value t _,_⟩] => t
  | _ => none

def powerAt (m : Machine) (s : Scalars) (p : Site) (t : Ground) (x y : Value) : Code :=
  match m.types.integerLayout t with
  | none => values [s.mathPow t x y]
  | some k =>
    let exp := s.bits k y
    if k.signed && exp.msb then trap p "negative integer exponent"
    else values [s.word k ((s.bits k x) ^ exp.toNat)]

def binaryAt (m : Machine) (s : Scalars) (p : Site) (op : String) (t : Ground) (x y : Value) :=
  if op == "**" then powerAt m s p t x y else s.arithmetic p op t [x,y]

def fieldAt (m : Machine) (s : Scalars) (i : Input) (layout : Operators.Layout)
    (op : String) (xs : List Child) (e : Env) : Code :=
  let operate := if xs.length == 1 then fun t x _ => s.arithmetic i.site op t [x]
    else binaryAt m s i.site op
  observe m e xs fun args => match args with
    | [a,b] => Operators.expand layout s.fields s.build operate (values [a]) (values [b])
    | [a] => Operators.expand layout s.fields s.build operate (values [a]) (values [a])
    | _ => Choice.bad

def unaryOrPair (i : Input) (xs : List Child) (t : Ground) :=
  operands i xs ∧ xs.all (fun x => x.raw.length == 1) ∧
    i.groups = [dataAt (xs.map fun _ => t)]

def pairAt (m : Machine) (i : Input) (x y : Child) (a b : Supply) (op : String)
    (mode : Operators.Mode) :=
  x.raw = [a] ∧ y.raw = [b] ∧ operands i [x,y] ∧
    Operators.select m.types op i.hint a b = mode

def knownInt (c : CallsAt) (s : Scalars) (x : Child) : Option Int :=
  match x.raw with
  | [.untyped (.scalar (.whole v))] => some v
  | [.typed _ .constant] => (c.known x.input.here 0).map s.integer
  | _ => none

def knownText (c : CallsAt) (s : Scalars) (x : Child) : Option Operators.Text :=
  match x.raw with
  | [.untyped (.text bs)] => some ⟨bs,none⟩
  | [.typed t .constant] => (c.known x.input.here 0).map fun v => ⟨s.bytes v,some t⟩
  | _ => none

def knownItems (m : Machine) (c : CallsAt) (s : Scalars) (x : Child) :
    Option (Collection.Literal Ground Value) := do
  let [.typed t .constant] := x.raw | none
  let v ← c.known x.input.here 0
  let kind ← match underlying m.types t with
    | .fixed _ el => pure (Collection.Kind.array el)
    | .slice el => pure (.slice t el)
    | _ => none
  return ⟨kind,s.contents t v⟩

def constArgs (xs : List Child) :=
  [Grouping.mk (.each (xs.map fun _ => .value none true)) xs.length]

def textTerm (s : Scalars) (out : Operators.Text) : Code :=
  match out.ty with
  | none => skip
  | some t => values [s.text t out.bytes]

def arrayRights (xs : List Child) : Authority
  | .item j :: tail => xs[j]?.bind (fun x => x.meaning.access.head?.bind fun a => a.copy tail)
  | _ => none

def findAt (m : Machine) (s : Scalars) (t key : Ground) (neg : Bool) (x y : Value) :=
  match underlying m.types t with
  | .fixed .. | .slice _ | .dynamic _ | .aggregate "fixed-capacity" _ =>
    Collection.scan (m.domain key) neg x (s.cells t y)
  | _ => .bind (s.containsKey t y x) fun bs =>
    values [(m.domain bool).bit ((m.domain bool).read bs != neg)]

-- The raw array length is part of the syntax. A variable with an
-- array type cannot be treated as a contextually typed bracket literal.
inductive Expression where
  | binary (op : String)
  | complement
  | interval (closed negate : Bool)
  | array
  | member (negate : Bool) (literal : Option Nat)
  | extreme (high : Bool) (spread : List Bool)

def spreadWidth (n : Native) (element t : Ground) (spread : Bool) : Option Bool :=
  if !spread then if element == t then some false else none
  else match underlying n t with
    | .fixed k el => if el == element && k > 0 then some false else none
    | .slice el => if el == element then some true else none
    | _ => none

def extremum (m : Machine) (s : Scalars) (el : Ground) (xs : List Child)
    (high opt : Bool) (spreads : List Bool) (env : Env) :=
  let gather := (xs.zip spreads).map fun (x,spread) =>
    if !spread then x.eval m env
    else Term.bind (x.eval m env) fun vs => match vs,x.results with
      | [v],[t] => Control.ordered (s.cells t v)
      | _,_ => Choice.bad
  let d := m.domain el
  Collection.reduce (fun a b => if d.test (if high then .lt else .gt) a b then b else a)
    (m.zero el) d opt gather

inductive ExpressionAt (m : Machine) (c : CallsAt) (s : Scalars) : Clause Expression where
  | power {i : Input} (x y : Child) {a b : Supply} {l r : Edge} (t : Ground) :
      i.here.rule = .extension "expr-power" → i.groups = [dataAt [t,t]] →
      pairAt m i x y a b "**" .power → x.edges = [l] → y.edges = [r] →
      Operators.power m.types s.facts i.hint a b (knownInt c s y) t l r →
      ExpressionAt m c s (.binary "**") i [x,y] (ordinary [t])
        (join [x,y] (fun e => Arithmetic.binary (x.eval m e) (y.eval m e) (powerAt m s i.site t)) [clear])
  | literalPower {i : Input} (x y : Child) (a b : Int) (v : Supply) :
      i.here.rule = .extension "expr-power" → i.groups = constArgs [x,y] →
      pairAt m i x y (.untyped (.scalar (.whole a))) (.untyped (.scalar (.whole b))) "**" .literalPower →
      Operators.literalPower a b = some v →
      ExpressionAt m c s (.binary "**") i [x,y] [v] (join [] (fun _ => skip) [clear])
  | exact {i : Input} (op : String) (x y : Child) {a b : Supply} {l r : Edge}
      (t : Ground) (act : Raw.ScalarOp.OperationAt) :
      i.here.rule = .extension "number-big" → i.groups = [dataAt [t,t]] →
      pairAt m i x y a b op .logical → x.edges = [l] → y.edges = [r] →
      Operators.logical m.types i.site op i.hint a b t l r act →
      ExpressionAt m c s (.binary op) i [x,y] (ordinary [act.output])
        (join [x,y] (fun e => observe m e [x,y] (s.exact act)) [clear] [(i.site,.allocate)])
  | record {i : Input} (op : String) (xs : List Child) (t : Ground) (layout : Operators.Layout) :
      i.here.rule = .extension "expr-struct" → unaryOrPair i xs t →
      Operators.fieldwise m.types s.facts op t (xs.flatMap Child.raw) (xs.flatMap Child.edges) layout →
      ExpressionAt m c s (if xs.length == 1 then .complement else .binary op)
        i xs (ordinary [t]) (join xs (fieldAt m s i layout op xs) [clear])
  | repeatText {i : Input} (x y : Child) (first : Bool) {a b : Supply}
      (text out : Operators.Text) (k : Int) :
      i.here.rule = .extension "expr-repeat" → i.groups = constArgs [x,y] →
      pairAt m i x y a b "*" (.times first) →
      knownText c s (if first then x else y) = some text →
      knownInt c s (if first then y else x) = some k →
      Operators.repetition m.types text (Operators.fixedType (if first then b else a)) k = some out →
      ExpressionAt m c s (.binary "*") i [x,y] [out.supply] (join [] (fun _ => textTerm s out) [clear])
  | concat {i : Input} (x y : Child) {a b : Supply} (l r out : Collection.Literal Ground Value)
      (t : Ground) :
      i.here.rule = .extension "expr-concat" → i.groups = constArgs [x,y] →
      pairAt m i x y a b "++" .join →
      knownItems m c s x = some l → knownItems m c s y = some r →
      Operators.joined m.types a b l r out t →
      ExpressionAt m c s (.binary "++") i [x,y] [.typed t .constant]
        (join [] (fun _ => values [s.literal t out.items]) [fun _ => some i.site])
  | interval {i : Input} (x lo hi : Child) (t : Ground) (closed neg : Bool) :
      i.here.rule = .extension "expr-interval" → i.groups = [dataAt [t,t,t]] →
      operands i [x,lo,hi] → s.ordered t →
      ExpressionAt m c s (.interval closed neg) i [x,lo,hi] (ordinary [bool])
        (join [x,lo,hi] (fun e => Choice.interval (m.domain t) closed neg
          (x.eval m e) (lo.eval m e) (hi.eval m e)) [clear])
  | array {i : Input} (xs : List Child) (t : Ground) :
      i.here.rule = .extension "expr-array" → i.groups = [⟨.literalArray,xs.length⟩] →
      operands i xs → element m.types i.want (xs.map Child.output) = some t →
      ExpressionAt m c s .array i xs [.typed (.fixed xs.length t)
        (if xs.all (fun x => x.raw.all Operators.constant) then .constant else .value)]
        (join xs (fun e => .bind (direct m e xs)
          (fun vs => values [s.literal (.fixed xs.length t) vs])) [arrayRights xs]
            (copies i.site (xs.flatMap Child.edges)))
  | member {i : Input} (x y : Child) (neg : Bool) (len : Option Nat) (t key : Ground) :
      i.here.rule = .extension "expr-membership" → i.groups = [⟨.member len,2⟩] →
      operands i [x,y] → y.results = [t] → keyType m.types t = some key →
      (len.isSome ↔ y.input.here.rule = .extension "expr-array") →
      ExpressionAt m c s (.member neg len) i [x,y] (ordinary [bool])
        (join [x,y] (fun e => Collection.member (x.eval m e) (y.eval m e) (findAt m s t key neg)) [clear])
  | extreme {i : Input} (xs : List Child) (high : Bool) (spread : List Bool) (el : Ground)
      (ts : List Ground) (opt : List Bool) :
      i.here.rule = .extension "expr-extrema" → i.groups = [dataAt ts] → operands i xs →
      ts.length = spread.length → spread.contains true → s.ordered el →
      (ts.zip spread).mapM (fun (t,b) => spreadWidth m.types el t b) = some opt →
      ExpressionAt m c s (.extreme high spread) i xs (ordinary (if opt.contains true then [el,bool] else [el]))
        (join xs (extremum m s el xs high (opt.contains true) spread)
          (List.replicate (if opt.contains true then 2 else 1) clear))

end Production.Standard.General.Spec.Calculus
