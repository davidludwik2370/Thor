import P3Operands

namespace Production.Standard.Calls.Capture
open PartC
set_option autoImplicit false

-- A name may change but the position may not. Physical argument
-- compatibility is strictly weaker than source-level compatibility.
theorem sameABI (i j : Nat) (distinct : i ≠ j) (before after : List Port) (r : Option Port) :
    let a : Arrow := ⟨false,before ++ [.info (.supplied true (.argument i))] ++ after,r⟩
    let b : Arrow := ⟨false,before ++ [.info (.supplied true (.argument j))] ++ after,r⟩
    a.abi = b.abi ∧ a.accepts b = false := by
  simp [Arrow.abi,Port.value,Detail.value,Arrow.accepts,distinct]

theorem omitted (raw : ThorInput.Bytes) (p : Site) (name : String)
    (xs : List (List Node)) (i : Nat) (missing : xs.length ≤ i) :
    observation raw p name xs (.argument i) = some (stringValue "") := by
  simp [observation,List.getElem?_eq_none missing]

theorem original (raw : ThorInput.Bytes) (p : Site) (name : String) (xs : List (List Node))
    (i : Nat) (part : List Node) (found : xs[i]? = some part) (spelling : String)
    (canonical : render (raw.length+1) part = some spelling) :
    observation raw p name xs (.argument i) = some (stringValue spelling) := by
  simp [observation,found,canonical]

-- The code for the original argument occurs exactly once, even if
-- evaluating it performs I/O, mutates storage or calls another procedure.
theorem once (c : Check) (read : List Node → Option Expr) (key : String) (p : Site)
    (x y : String) (xs : List Node) (e : Expr) (v : Value) (what : Capture)
    (operandOk : read xs = some e)
    (seen : observation c.catalogue.source p key [xs] what = some v) :
    (captured c read key p [xs] [(x,.int),(y,.info (.supplied true what))] []).map
      (fun args => args.flatMap Expr.code) = some (e.code ++ [.push (.record v)]) := by
  simp [captured,guard,List.zipIdx,Ty.capture,operand,operandOk,seen]

theorem cannotOverride (c : Check) (read : List Node → Option Expr) (key : String) (p : Site)
    (x y : String) (xs extra : List Node) (e : Expr) (blame : Site) (what : Capture)
    (operandOk : read xs = some e) (located : region extra = some blame) :
    (captured c read key p [xs,extra] [(x,.int),(y,.info (.supplied true what))] []).map
      (fun args => args.flatMap Expr.code) =
      some (e.code ++ [.push (.invalid ⟨"check","call-site",blame,[]⟩)]) := by
  simp [captured,guard,List.zipIdx,Ty.capture,operand,operandOk,located]

end Production.Standard.Calls.Capture
