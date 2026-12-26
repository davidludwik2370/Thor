import P3ConstantOutput

/- Source-side case and result selection. Keep the selector and any
   enclosing operands on the stack. Every tested label consumes a copy.
   Only the selected path removes the saved value and runs its result. -/
namespace Production.Standard.Calls.Decision
open PartC
open Choice (Terms)
set_option autoImplicit false

abbrev Reader := Terms → Option Expr

def truth (closed : Bool) (x lo hi : BitVec 64) :=
  decide (lo.toInt ≤ x.toInt) &&
    (if closed then decide (x.toInt ≤ hi.toInt) else decide (x.toInt < hi.toInt))

def inside (closed : Bool) (stack : List Datum) : Option (List Datum) := do
  let .number hi :: .number lo :: .number x :: vs := stack | none
  return .flag (truth closed x lo hi) :: vs

-- A delimiter group is already one node. Only unmatched questions at
-- this level can consume colons before the current pair closes.
def colon : Terms → Nat → Option Nat
  | [],_ => none
  | t::ts,n =>
    if t.text == ":" && n == 0 then some 0
    else (colon ts (if t.text == "?" then n+1 else if t.text == ":" then n-1 else n)).map Nat.succ

def conditional (read : Reader) (ts : Terms) : Option Expr := do
  let test := ts.takeWhile (·.text != "?")
  let q::arms := ts.drop test.length | none
  let i ← colon arms 0
  let condition ← read test
  guard (condition.ty == some .bool)
  let a ← read (arms.take i)
  let b ← read (arms.drop (i+1))
  let some t := a.ty | none
  guard (b.ty == some t && (t.plain || t.callable))
  return ⟨some t,governing condition.code (a.code ++ b.code) ++ [.branch q.site a.code b.code],
    a.untyped && b.untyped⟩

def rangeToken (t : Node) := ["..","..<","..="].contains t.text

def endpoints (read : Reader) (bounds : Terms) (legacy : Bool) : Option (List Step) := do
  let lo := bounds.takeWhile (!rangeToken ·)
  let op::hi := bounds.drop lo.length | none
  guard (legacy || op.text != "..")
  let l ← argumentIndex read lo
  let r ← argumentIndex read hi
  return l ++ r ++ [.interval (op.text == "..=")]

-- A typed fixed literal must name the actual number of elements. An
-- inferred literal gets the matching type from the needle or reduction.
def array (c : Check) (ts : Terms) : Option (Option Ty × List Terms) := do
  let box::tail := Choice.ungroup ts | none
  guard (box.text == "[")
  if tail.isEmpty then return (none,Choice.elements box.body)
  let last ← tail.getLast?
  guard (last.text == "{" && !box.body.isEmpty)
  let ty ← c.catalogue.resolve tail.dropLast
  let items := Choice.elements last.body
  if box.body.map Node.text != ["?"] then
    guard (c.endpoint box.body == some (Int.ofNat items.length))
  return (some ty,items)

def membership (c : Check) (read : Reader) (left : Terms) (op : Node) (bounds : Terms) :
    Option Expr := do
  let x ← read left
  let some t := x.ty | none
  let tail := if op.text == "not_in" then [Step.negate] else []
  if let some (explicitType,items) := array c bounds then
    guard (t == .int || t == .bool)
    let args ← items.mapM read
    guard (args.all fun v => v.ty == some .int || v.ty == some .bool)
    -- An untyped needle cannot supply a concrete context for a nonempty
    -- list. Use the first element there. Explicit arrays keep their type.
    let first := args.head? >>= Expr.ty
    let element := explicitType.getD (if x.untyped then first.getD t else t)
    guard (element == .int || element == .bool)
    let container ← if element == t then pure [] else do
      pure [Cause.mk "check" "expr-membership" (← region (left ++ op :: bounds)) []]
    let bad := (items.zip args).filter fun e => e.2.ty != some element
    let problems ← bad.mapM fun e => do
      let related ← if explicitType.isSome then pure [] else pure [← region left]
      pure (Cause.mk "check" "expr-membership" (← region e.1) related)
    return ⟨some .bool,x.code ++ args.flatMap Expr.code ++
      (.reduce .contains (args.length+1) (container ++ problems) :: tail),false⟩
  guard (t == .int)
  if let some collection := read bounds then
    if let some (.table k) := collection.ty then
      guard (k != .growing)
      let site ← region (left ++ op :: bounds)
      return ⟨some .bool,x.code ++ collection.code ++ [.gather site (.query k true)] ++ tail,false⟩
  let limits ← endpoints read (Choice.ungroup bounds) true
  return ⟨some .bool,x.code ++ limits ++ tail,false⟩

def extrema (c : Check) (read : Reader) (name : String) (terms : Terms) : Option Expr := do
  let rows := Choice.elements terms
  let spread::values ← rows.getLast? | none
  guard (spread.text == "**")
  let (explicitType,items) ← array c values
  guard (!items.isEmpty && explicitType.all (· == .int))
  let args ← (rows.dropLast ++ items).mapM read
  guard (args.all (·.ty == some .int))
  let op := if name == "min" then Reduction.minimum else Reduction.maximum
  return ⟨some .int,args.flatMap Expr.code ++ [.reduce op args.length []],false⟩

def untypedRecord (terms : Terms) : Option Node := do
  let [box] := terms | none
  guard (box.text == "{")
  return box

-- Inference may start with the right operand. The execution order
-- is always left before right, including a contextual anonymous record.
def contextual (c : Check) (read : Reader) (ty : Option Ty) (box : Node) : Option Expr := do
  let some (.record shape) := ty | none
  construct c read shape box.body

def operands (c : Check) (read : Reader) (left right : Terms) : Option (Expr × Expr) := do
  if let some box := untypedRecord left then
    let b ← read right
    return (← contextual c read b.ty box,b)
  let a ← read left
  if let some box := untypedRecord right then return (a,← contextual c read a.ty box)
  return (a,← read right)

def operation (c : Check) (read : Reader) (terms : Terms) (index : Nat) : Option Expr := do
  let op ← terms[index]?
  let left := terms.take index
  let right := terms.drop (index+1)
  if let some k := c.constant terms then return ← materialize k
  if let some problem := Constants.issue c terms index then
    return ⟨some (.info .text),[.push (.invalid problem)],false⟩
  if Predicate.isMember op.text then return ← membership c read left op right
  if (op.text == "==" || op.text == "!=") &&
      (left.map Node.text == ["nil"] || right.map Node.text == ["nil"]) then
    let nilFirst := left.map Node.text == ["nil"]
    let v ← read (if nilFirst then right else left)
    guard (v.ty.any Ty.callable)
    let nilCode := [Step.push (.pointer none)]
    let code := if nilFirst then nilCode ++ v.code else v.code ++ nilCode
    return ⟨some .bool,code ++ [.binary (if op.text == "==" then .eq else .ne)],false⟩
  let (a,b) ← operands c read left right
  let some ty := a.ty | none
  guard (b.ty == some ty)
  if let .record shape := ty then
    let format ← Arithmetic.describe c.catalogue shape
    let kind ← Arithmetic.named op.text
    return ⟨some ty,a.code ++ b.code ++ [.arithmetic (← region terms) kind format none],false⟩
  if op.text == "**" then
    guard (ty == .int)
    let p ← region terms
    -- The exponent alone determines the static obligation (expr-power).
    let invalid := (c.endpoint right).any (· < 0)
    -- Do not default an unrepresentable constant to a wrapping operation.
    guard (invalid || !(a.untyped && b.untyped))
    let problem := if invalid then some (Cause.mk "check" "expr-power" p []) else none
    return ⟨some ty,a.code ++ b.code ++ [.arithmetic p .power none problem],false⟩
  combine a op.text b

def tagged : Terms → Bool
  | s::more => s.text == "switch" && more.getLast?.any (·.text == "{")
  | [] => false

def label (read : Reader) (t : Ty) (terms : Terms) : Option (List Step) := do
  let first::more := terms | none
  let comparison := Choice.prefixOp first.text
  if !comparison && terms.any rangeToken then
    guard (t == .int)
    return .duplicate :: (← endpoints read terms false)
  let op ← if comparison then infixOp first.text else some Op.eq
  guard (t == .int || op == .eq || op == .ne)
  let rhs ← read (if comparison then more else terms)
  guard (rhs.ty == some t)
  return .duplicate :: (rhs.code ++ [.binary op])

def alternatives : List (List Step) → List Step
  | [] => [.push (.flag false)]
  | [test] => test
  | test::more =>
    let rest := alternatives more
    governing test rest ++ [.short true rest]

structure Arm where
  loc : Site
  predicate : List Step
  result : Terms

structure Selection where
  key : List Step
  arms : List Arm
  fallback : Terms

def parse (c : Check) (read : Reader) (terms : Terms) (isValue := true) : Option Selection := do
  guard (tagged terms)
  let group ← terms.getLast?
  let selector := terms.dropLast.drop 1
  let value ← if selector.isEmpty then some (Expr.mk (some .bool) [.push (.flag true)] false)
    else read selector
  let some t := value.ty | none
  guard (t == .int || t == .bool)
  let cs ← Choice.parseCases (!selector.isEmpty) group.body
  let _ ← Choice.verifyLabels (Choice.literalValue c.catalogue.constants c.here.weight) cs
  let strip := fun (ts : Terms) => do
    if !isValue then return ts
    let [row] := Choice.statements ts | none
    return row
  guard (!isValue || cs.otherwise.isSome)
  let otherwise ← strip (cs.otherwise.getD [])
  let arms ← cs.ordered.mapM fun a => do
    let body ← strip a.body
    let loc ← region a.labels.flatten
    let tests ← a.labels.mapM (label read t)
    return Arm.mk loc (alternatives tests) body
  return ⟨value.code,arms,otherwise⟩

structure Path where
  loc : Site
  test : List Step
  result : List Step

def ladder : List Path → List Step → List Step
  | [],fallback => .discard :: fallback
  | p::ps,fallback =>
    let rest := ladder ps fallback
    governing p.test (p.result ++ rest) ++ [.branch p.loc (.discard :: p.result) rest]

def Selection.dispatch (s : Selection) (arm : Terms → Option (List Step))
    (fallback : List Step) : Option (List Step) := do
  let paths ← s.arms.mapM fun a => do
    return Path.mk a.loc a.predicate (← arm a.result)
  let body := ladder paths fallback
  return governing s.key body ++ body

def result (c : Check) (read : Reader) (ts : Terms) : Option Expr := do
  let choice ← parse c read ts
  let fallback ← read choice.fallback
  let some t := fallback.ty | none
  guard t.plain
  let code ← choice.dispatch (fun arm => do
    let e ← read arm
    guard (e.ty == some t)
    return e.code) fallback.code
  return ⟨some t,code,false⟩

end Production.Standard.Calls.Decision
