import P3Decisions

/- A normal result list is in declaration order. Its evaluation leaves
   the last value on top, just like separate right-hand expressions.
   External returns and resume use declaration order instead. Only the
   call boundary changes this convention. -/
namespace Production.Standard.Calls.Results
open PartC
set_option autoImplicit false

structure Bundle where
  types : List Ty
  code : List Step

def zero : Ty → Option Datum
  | .int => some (.number 0)
  | .bool => some (.flag false)
  | .record r => some (.record ⟨r.layout.identity,List.replicate r.layout.width 0,[]⟩)
  | _ => none

def init (out : Env) : Option (List Step) := do
  return (← out.mapM fun (_,b) => do
    let v ← zero b.ty
    return [Step.push v,.bind b.atName b.atName]).flatten

def producer (c : Check) (read : List Node → Option Expr) (xs : List Node) :
    Option Bundle := do
  let (name,group) ← match xs with
    | [f,g] => do guard f.id; pure (f.text,g)
    | [pkg,dot,f,g] => do
      guard (pkg.id && dot.text == "." && f.id && (c.locals.lookup pkg.text).isNone)
      pure (pkg.text ++ "." ++ f.text,g)
    | _ => none
  let h ← c.globals.lookup name
  guard (group.text == "(" && h.outputs.length > 1 && h.dependent.isNone &&
    (c.locals.lookup name).isNone)
  let p ← region xs
  let parts := arguments group.body
  let args ← if !h.defaults.isEmpty || h.params.any (·.2.ty.capture.isSome) then
      captured c read name p parts (h.params.map fun (k,b) => (k,b.ty)) h.defaults
    else actuals c read h parts
  let call ← application c name p args
  let target ← if h.poly then do
      let inst ← specialize h (← args.mapM Expr.ty)
      pure inst.head
    else pure h
  guard (target.results.all Ty.plain)
  return ⟨target.results,call.code ++ [.unpack target.results.length]⟩

def keyword (n : Node) := ["or_else","or_return","or_panic"].contains n.text

def problem (p : Site) (rule := "optional-list") : List Step :=
  [.push (.invalid ⟨"check",rule,p,[]⟩)]

def fallback (c : Check) (read : List Node → Option Expr) (types : List Ty)
    (mask : List Bool) (xs : List Node) : Option (List Step) := do
  if let [t] := types then
    let v ← read xs
    guard (v.ty == some t)
    return v.code
  let [g] := xs | none
  guard (g.text == "(" && types.length == mask.length)
  let parts := arguments g.body
  let rows := if parts.getLast?.any List.isEmpty then parts.dropLast else parts
  guard (parts.length > 1)
  if rows.length != types.length then
    -- The cause prevents execution. Keep the arity of the rejected
    -- expression so the permission pass can still check surrounding code.
    return problem g.site ++ List.replicate (types.length - 1) .duplicate
  let codes ← ((types.zip mask).zip rows).mapM fun ((t,blank),row) => do
    let p ← region row
    if (row.map Node.text == ["_"]) != blank then return problem p
    -- A placeholder keeps positional alignment until the corresponding
    -- discard. It performs no user evaluation or storage operation.
    if blank then return [Step.push (← zero t)]
    let v ← operand c read t row
    if v.ty != some t then
      guard (v.untyped && [.int,.bool].contains t && v.ty.any ([Ty.int,.bool].contains ·))
      return problem p
    return v.code
  return codes.flatten

def propagate (h : Header) (p : Site) : List Step :=
  if h.results.getLast? == some .bool && (h.results.length == 1 || h.resultVars.length == h.results.length) then
    [.abort p (.propagate (h.resultVars.dropLast.map (·.2.atName)))]
  else problem p "optional-return" ++ [.discard]

-- Panic reports the operand exactly as written, including whitespace.
-- The location covers the operation with its postfix operator.
def panicAt (c : Check) (p : Site) (operandSite : Site) : Option Step := do
  let raw := c.catalogue.source
  guard (operandSite.2.2 ≤ raw.length)
  let bytes := (raw.take operandSite.2.2).drop operandSite.2.1
  let original ← String.fromUTF8? ⟨(bytes.map UInt8.ofNat).toArray⟩
  let procName := String.ofList (c.here.symbol.toList.reverse.takeWhile (· != '.')).reverse
  return .abort p (.panic ("unexpected failure\n  expression: " ++ original ++
    "\n  procedure: " ++ procName ++ "\n  error: false"))

def choose (c : Check) (read : List Node → Option Expr) (xs : List Node)
    (discarded : Option (List Bool) := none) : Option Bundle := do
  let lhs := xs.takeWhile (!keyword ·)
  let bundle ← producer c read lhs
  let tag::rhs := xs.drop lhs.length | return bundle
  let p ← region xs
  guard (bundle.types.getLast? == some .bool)
  let payload := bundle.types.dropLast
  let mask := discarded.getD (List.replicate payload.length false)
  guard (mask.length == payload.length)
  let failure ← match tag.text,rhs with
    | "or_return",[] => some (propagate c.here p)
    | "or_panic",[] => do pure [← panicAt c p (← region lhs)]
    | "or_else",_ => do
      let defaults ← fallback c read payload mask rhs
      pure (List.replicate payload.length Step.discard ++ defaults)
    | _,_ => none
  return ⟨payload,bundle.code ++ [.branch p [] failure]⟩

def scalar (c : Check) (read : List Node → Option Expr) (xs : List Node) : Option Expr := do
  let r ← choose c read xs
  let [t] := r.types | none
  return ⟨some t,r.code,false⟩

-- A parenthesized subexpression is one node. Do not reassociate a
-- low-precedence fallback with only the last term of a binary operand.
-- Unlike or_panic, an ungrouped or_return in a binary operation is an
-- error even if the producer can never fail.
def ungrouped (c : Check) (read : List Node → Option Expr) (xs : List Node) :
    Option Expr := do
  let last ← xs.getLast?
  if last.text != "or_return" then return ← read xs
  let value ← scalar c read xs
  return {value with code := problem (← region xs) "optional-return"}

end Production.Standard.Calls.Results
