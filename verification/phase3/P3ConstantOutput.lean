import P3Operands

namespace Production.Standard.Constants
open PartC Calls
open ThorInput (Bytes)
open ThorFrontResolve (spelling)
set_option autoImplicit false

-- This renderer is only for the single-argument println boundary. Keep
-- a constant array as a sequence until that use. More elaborate quoted
-- strings require the library's escape rules, so leave them to later rules.
def render : Cell → Option Bytes
  | .num x => some (spelling (toString x))
  | .bit b => some (spelling (toString b))
  | .string bs => do
    guard (bs.all fun c => 32 ≤ c && c ≤ 126 && c != 34 && c != 92)
    return [34] ++ bs ++ [34]
  | .empty => some [91,93]
  | .borrowed _ row => render row
  | .cons head tail => do
    let x ← render head
    let 91::rest ← render tail | none
    return [91] ++ x ++ (if rest == [93] then [] else [44,32]) ++ rest

def display (q : Sequence) : Option Expr := do
  guard (q.elem != .unknown)
  let result ← render q.cell
  return ⟨some (.info .text),[.push (.record ⟨"string",result,[]⟩)],false⟩

def runtime (c : Check) (xs : Choice.Terms) (t : Ty) : Bool :=
  match Choice.ungroup xs with
  | [x] => (c.locals.lookup x.text).any fun v => v.ty.value == t
  | _ => false

-- Diagnose only definite failures. An unavailable evaluation is not
-- evidence of a runtime operand. A constant may require another rule.
def badProduct (c : Check) (l r : Choice.Terms) : Bool :=
  match c.constant l,c.constant r with
  | some (.text t),some (.integer n) => !repeatable t n
  | some (.text _),none => runtime c r .int
  | none,some (.integer _) => runtime c l (.info .text)
  | none,none => runtime c l (.info .text) && runtime c r .int
  | _,_ => false

def issue (c : Check) (terms : Choice.Terms) (i : Nat) : Option Cause := do
  let op ← terms[i]?
  let left := terms.take i
  let right := terms.drop (i+1)
  let site ← region terms
  if op.text == "*" then
    guard (badProduct c left right || badProduct c right left)
    return ⟨"check","expr-repeat",site,[]⟩
  guard (op.text == "++")
  let entries ← Choice.sequences c.constant terms
  let (origin,a) ← entries.head?
  let wrongKind := entries.find? fun (_,q) => (outer site a.outer q.outer).isNone
  if let some (whereAt,_) := wrongKind then return ⟨"check","expr-concat",whereAt,[]⟩
  let some established := anchor (entries.map Prod.snd) |
    return ⟨"check","expr-concat",origin,[]⟩
  let (bad,_) ← entries.find? fun (_,q) => !q.flexible && q.elem != established.elem
  return ⟨"check","expr-concat",bad,[]⟩

end Production.Standard.Constants
