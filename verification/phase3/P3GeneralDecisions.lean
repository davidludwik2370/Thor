import P3GeneralFallback
import P3GeneralChoice

/- A switch captures its subject once, then tests the alternatives
   in source order. A default can appear anywhere. Only a statement
   may enter the following arm without testing its labels. -/
namespace Production.Standard.General.Reference.Surface
open PartC Resolved.Core
set_option autoImplicit false

abbrev TestsAndBodies := List (Option Expr × Expr)

structure Decision where
  site : Site
  subject : Option Expr
  rows : List (Option Expr × Terms)
  exhaustiveEnum : Bool

def Decision.close (d : Decision) (body : Expr) : Expr :=
  match d.subject with
  | none => body
  | some e => .local [(d.site,[])] e body

def joined : List Expr → Option Expr
  | [] => none
  | [e] => some e
  | e::tail => do
    return .conditional e (.literal (.data (.flag true))) (← joined tail)

-- The comparison of the lower endpoint cannot suppress the evaluation
-- of the upper endpoint. Only the subsequent comparisons short circuit.
def spanTest (p : Site) (closed : Bool) (v lo hi : Expr) : Expr :=
  let a : Callee := ((p.1,p.2.1,p.2.1),[])
  let b : Callee := ((p.1,p.2.2,p.2.2),[])
  .local [a,b] (.list [lo,hi])
    (.conditional (.primitive p (.binary .le) [.name a,v])
      (.primitive p (.binary (if closed then .le else .lt)) [v,.name b])
      (.literal (.data (.flag false))))

def testLabel (parse : Reader) (selector : Option (Abi × Expr)) (label : Terms) :
    Option Expr := do
  let some (t,v) := selector | expect parse (.base .bool) label
  let head::rest := label | none
  let atUse ← Calls.region label
  if Choice.prefixOp head.text then
    return .primitive atUse (.binary (← Calls.infixOp head.text)) [v,← expect parse t rest]
  let lo := label.takeWhile fun x => x.text != "..<" && x.text != "..="
  if let op::hi := label.drop lo.length then
    guard (t == .base .int)
    return spanTest atUse (op.text == "..=") v (← expect parse t lo) (← expect parse t hi)
  return .primitive atUse (.binary .eq) [v,← expect parse t label]

-- Non-enum integer cases inherit Odin's duplicate-key check. For
-- a..<b the key is a. For a..=b the keys are a and b. An interior
-- overlap alone is legal. Enum cases need their own coverage rule.
def keyTerms (xs : Terms) : List Terms :=
  if xs.head?.any (fun x => Choice.prefixOp x.text) then [] else
  let lo := xs.takeWhile (fun x => x.text != "..<" && x.text != "..=")
  match xs.drop lo.length with
  | op::hi => if op.text == "..=" then [lo,hi] else [lo]
  | [] => [xs]

def uniqueKeys (f : Choice.Evaluate) (cs : Choice.Cases) : Bool :=
  let labels := cs.ordered.flatMap Choice.Arm.labels
  let keys := (labels.flatMap keyTerms).filterMap f
  decide (keys.filterMap fun v => match v with
    | .integer n => some n | _ => none).Nodup &&
    decide (keys.filterMap Choice.asBool).Nodup && Choice.uniqueText f cs

-- Once the labels are typed, the coverage test only needs their integer
-- codes. A dynamic test has no static witness and cannot cover a member.
def enumDomain : General.Choice.Domain Int where
  test r a b := match r with
    | .eq => a == b | .ne => a != b
    | .lt => decide (a < b) | .gt => decide (b < a)
    | .le => decide (a ≤ b) | .ge => decide (b ≤ a)
  bit b := if b then 1 else 0
  read xs := xs == [1]
  boolean b := by cases b <;> decide +kernel

structure EnumTest where
  tree : Expr
  pat : Option (General.Choice.Pattern Int) := none
  keys : List Int := []

def enumCovered (fields : EnumLayout.Fields) (labels : List EnumTest) : Bool :=
  fields.all fun (_,n) =>
    labels.any fun label => label.pat.any (General.Choice.covers enumDomain n)

def enumTest (s : Scope) (parse : Reader) (t : Abi) (place : Expr) (label : Terms) :
    Option EnumTest := do
  let p ← Calls.region label
  let v := relabel p t t.storage place
  let typed := fun ts => do
    let e ← expect parse t ts
    guard (s.typeOf e == some t)
    pure (relabel p t t.storage e)
  let head::rest := label | none
  if Choice.prefixOp head.text then
    return {tree := .primitive p (.binary (← Calls.infixOp head.text)) [v,← typed rest]}
  let lo := label.takeWhile fun x => x.text != "..<" && x.text != "..="
  if let op::hi := label.drop lo.length then
    let closed := op.text == "..="
    let a ← typed lo
    let b ← typed hi
    let left ← knownIntegral a
    let right ← knownIntegral b
    guard (if closed then left ≤ right else left < right)
    return ⟨spanTest p closed v a b, some (.span closed left right),
      if closed && left != right then [left,right] else [left]⟩
  let e ← typed label
  let n := knownIntegral e
  return ⟨.primitive p (.binary .eq) [v,e],n.map General.Choice.Pattern.exactValue,n.toList⟩

def partialSelector (xs : Terms) :=
  match xs with
  | hash::modifier::kw::_ =>
    hash.text == "#" && modifier.text == "partial" && kw.text == "switch" &&
      hash.site.2.2 == modifier.site.2.1
  | _ => false

def decision (s : Scope) (parse : Reader) (xs : Terms) : Option Decision := do
  let optOut := partialSelector xs
  let key::rest := (if optOut then xs.drop 2 else xs) | none
  let arms ← rest.getLast?
  guard (key.text == "switch" && arms.text == "{")
  let ts := rest.dropLast
  let subject ← if ts.isEmpty then some none else ((parse none ts).bind Operand.tree).map some
  let selector ← subject.mapM fun e => do
    let t ← s.typeOf e
    guard (t.members.isSome || [Abi.base .int,.base .bool,.base (.info .text)].contains t)
    return (t,(.name (key.site,[]) : Expr))
  let cs ← Choice.parseCases subject.isSome arms.body
  let members := selector.bind (·.1.members)
  guard (!optOut || members.isSome)
  if subject.isSome && members.isNone then
    let lit := Choice.literalValue (staticCases s) s.here.weight
    guard (uniqueKeys lit cs)
  -- Preserve text order, including the default, for fallthrough.
  let []::parts := Calls.split "case" arms.body | none
  let mut tests := []
  let mut rows := []
  for part in parts do
    let one ← Choice.addArm subject.isSome {} part
    if let some body := one.otherwise then
      rows := (none,body)::rows
    else
      let [arm] := one.ordered | none
      let labels ← if members.isSome then do
          let (t,v) ← selector
          arm.labels.mapM (enumTest s parse t v)
        else arm.labels.mapM fun label => do
          pure ({tree := ← testLabel parse selector label} : EnumTest)
      let test ← joined (labels.map EnumTest.tree)
      if members.isSome then tests := labels ++ tests
      rows := (some test,arm.body)::rows
  if let some fields := members then
    guard (tests.flatMap EnumTest.keys).Nodup
    guard (optOut || enumCovered fields tests)
  return ⟨key.site,subject,rows.reverse,members.isSome && !optOut⟩

-- Without fallthrough there is no observable transition across a
-- default's textual position. Use its real body as the miss path.
def Decision.total (d : Decision) (arms : TestsAndBodies) : Option Expr := do
  let miss ← match arms.filter fun row => row.1.isNone with
    | [(none,otherwise)] => some otherwise
    | [] => if d.exhaustiveEnum then some (Resolved.Tree.trapAt d.site "unmatched enum value") else none
    | _ => none
  return d.close (.select d.site (arms.filter fun row => row.1.isSome) miss)

-- A nonreturning arm contributes no result types. Recognize only
-- resolved, unshadowed builtins whose operands are fully accounted for.
-- The source site belongs to the call, even under parentheses.
def stoppingArm (s : Scope) (body : Terms) : Option Expr := do
  let [row] := Choice.statements body | none
  let [f,args] := grouped s.here.weight row | none
  guard (args.text == "(" && builtinName s f.text)
  let p := Calls.span f.site args.site
  if f.text == "unreachable" then
    guard args.body.isEmpty
    return .trapAt p "unreachable"
  guard (f.text == "panic" || f.text == "panic_contextless")
  let [arg] := args.body | none
  let text ← Constants.literal arg.text
  return .trapAt p (← ThorFrontLex.decode text.bytes)

def resultRow (parse : Reader) (targets : Option (List Abi)) (body : Terms) :
    Option Expr := do
  let [row] := Choice.statements body | none
  let args := Calls.arguments row
  guard (!args.isEmpty)
  let values ← match targets with
    | some ts => do
      if args.length == 1 && ts.length > 1 then
        pure [demandPair (← (parse none row).bind Operand.tree)]
      else
        guard (ts.length == args.length)
        (args.zip ts).mapM fun (x,t) => expect parse t x
    | none => args.mapM fun x => (parse none x).bind Operand.tree
  return .list values

def resultSwitchWith (s : Scope) (testReader parse : Reader) (targets : Option (List Abi))
    (xs : Terms) : Option Expr := do
  let d ← decision s testReader xs
  let arms ← d.rows.mapM fun (test,body) => do
    if let some stop := stoppingArm s body then return (test,stop)
    return (test,← resultRow parse targets body)
  guard (targets.isSome || arms.any fun arm =>
    match arm.2 with | .list _ => true | _ => false)
  d.total arms

def resultSwitch (s : Scope) (parse : Reader) := resultSwitchWith s parse parse

def startsSwitch (xs : Terms) :=
  (xs.head?.any (·.text == "switch") || partialSelector xs) && xs.getLast?.any (·.text == "{")

-- The range delimiters are not binary operations. Split at the
-- membership precedence only after surrounding Boolean, comparison
-- and conditional operators have taken their operands.
def memberOf (s : Scope) (parse : Reader) (op : Calls.Node) (left right : Terms) :
    Option Operand := do
  let negative := op.text == "not_in"
  let invert := fun (e : Expr) => if negative then Resolved.Tree.primitive op.site .negate [e] else e
  let needle ← parse none left
  let body := grouped s.here.weight right
  let lower := body.takeWhile (fun x => !["..","..<","..="].contains x.text)
  if let delim::upper := body.drop lower.length then
    let low ← parse none lower
    let high ← parse none upper
    let closed := delim.text == "..="
    match needle,low,high with
    | .exact (.whole x),.exact (.whole a),.exact (.whole b) =>
      let yes := decide (a ≤ x) && (if closed then decide (x ≤ b) else decide (x < b))
      return .exact (.flag (yes != negative))
    | .text x,.text a,.text b =>
      guard (Constants.compatible x a && Constants.compatible x b)
      let yes := (← Search.bytes .le a.bytes x.bytes) &&
        (← Search.bytes (if closed then .le else .lt) x.bytes b.bytes)
      return .exact (.flag (yes != negative))
    | _,_,_ => pure ()
    let key : Callee := (op.site,[])
    let test := spanTest delim.site closed (.name key) (← low.tree) (← high.tree)
    return .term (invert (.local [key] (← needle.tree) test))
  let contents ← (parse none right).bind Operand.tree
  return .term (invert (.primitive op.site .membership [← needle.tree,contents]))

def branches (xs : Terms) :=
  startsSwitch xs || xs.any (fun t => t.text == "when" || t.text == "if")

-- Selection never transfers ownership of the predicate or the labels.
-- A caller may give only the result arms a retaining context.
def branching (s : Scope) (testReader parse : Reader) (goal : Option Abi) (xs : Terms) :
    Option Operand := do
  if startsSwitch xs then
    return .term (← resultSwitchWith s testReader parse (goal.map fun t => [t]) xs)
  if xs.any (·.text == "when") then
    let [yes,rest] := Calls.split "when" xs | none
    let [test,no] := Calls.split "else" rest | none
    guard (!yes.isEmpty && !no.isEmpty)
    let .flag choice ← Choice.literalValue (staticCases s) s.here.weight test | none
    return ← parse goal (if choice then yes else no)
  -- The two arms of the Odin postfix conditional are ordinary
  -- retained expressions. Evaluate only the chosen arm at runtime.
  if xs.any (·.text == "if") then
    let [yes,rest] := Calls.split "if" xs | none
    let [test,no] := Calls.split "else" rest | none
    let cond ← expect testReader (.base .bool) test
    let arm := fun ts => match goal with
      | some t => expect parse t ts
      | none => (parse none ts).bind Operand.tree
    return .term (.conditional cond (← arm yes) (← arm no))
  none

def selectedTerms (s : Scope) (xs : Terms) (skip := false) : Option Terms :=
  StaticGroup.select (staticCases s) (selection s s.here.weight) s.here.weight xs skip

def expression (s : Scope) : Nat → Reader
  | 0 => fun _ _ => none
  | n+1 => fun goal xs => do
    let parse := expression s n
    if Choice.tagged xs then
      let chosen ← StaticGroup.pick (staticCases s) (selection s s.here.weight) xs
      return ← parse goal chosen
    if branches xs then return ← branching s parse parse goal xs
    if xs.any Calls.Results.keyword then
      if let some e := optional s parse xs none then return .term e
      if xs.any (fun x => x.text == "or_else" || x.text == "or_return") then none
    if !xs.any (·.text == "?") then
      if let some (4,i) := Calls.weakest xs then
        return ← memberOf s parse (← xs[i]?) (xs.take i) (xs.drop (i+1))
    layer s parse goal xs

def read (s : Scope) (xs : Terms) :=
  (expression s s.here.weight none xs).bind Operand.tree

def buildText (s : Scope) := renderText s (expression s s.here.weight)

-- A direct initializer or result retains the selected allocation. Other
-- operands, including selector expressions, keep the ordinary rules.
def retainedText (s : Scope) : Nat → Reader
  | 0 => fun _ _ => none
  | n+1 => fun goal xs => do
    let body := grouped s.here.weight xs
    if let [token] := body then
      if Interpolation.tagged token then return .term (← buildText s token).2
    let ordinary := expression s s.here.weight
    if Choice.tagged body then return ← retainedText s n goal (← selectedTerms s body)
    if branches body then return ← branching s ordinary (retainedText s n) goal body
    if body.any (·.text == "?") then return ← ternary ordinary (retainedText s n) goal body
    ordinary goal body

-- A single expression producing a pack runs once. Distinct source
-- expressions receive the corresponding expected types independently.
def supply (s : Scope) (dest : List Abi) (xs : Terms) : Option (List Expr) := do
  let groups := Calls.arguments xs
  if let [one] := groups then
    if dest.length > 1 then
      let e := demandPair (← read s one)
      guard ((← s.pack e) == Resolved.Formation.valueTypes dest)
      return [e]
  guard (dest.length == groups.length)
  (groups.zip dest).mapM fun (g,t) => expect (retainedText s s.here.weight) t g

-- Apply the entire destination vector, e.g. a different contextual
-- numeric type for each component, before inferring the arm results.
def contextSupply (s : Scope) (dest : List Abi) (xs : Terms) : Option (List Expr) := do
  let xs ← selectedTerms s xs
  let body := grouped s.here.weight xs
  if startsSwitch body then
    return [← resultSwitchWith s (expression s s.here.weight)
      (retainedText s s.here.weight) (some dest) body]
  supply s dest xs

end Production.Standard.General.Reference.Surface
