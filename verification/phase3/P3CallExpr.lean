import P3Results
import P3Zip
import P3Gather

namespace Production.Standard.Calls
open PartC
set_option autoImplicit false

-- The grammar of the base is exactly that of a child expression.
-- Maps use the evaluated key directly. Sequences interpret it relative
-- to the captured extent and support ranges.
def subscript (c : Check) (read : List Node → Option Expr) (p : Site)
    (subject terms : List Node) : Option Expr := do
  let base ← read subject
  if base.ty == some (.table .pairs) then
    let key ← argumentIndex read terms
    return ⟨some .int,base.code ++ key ++ [.gather p (.query .pairs false)],false⟩
  guard (base.ty == some .slice || base.ty == some (.table .growing))
  return ← selection read p base.code terms c

-- One layer of the grammar. Children inherit the same reader, including
-- inside a new lexical environment introduced by a comprehension.
abbrev Interpret := Check → List Node → Option Expr

def exprLayer (read : Interpret) (c : Check) (xs : List Node) : Option Expr := do
    if Choice.tagged xs then return ← read c (← Choice.one c.catalogue.constants c.constant xs)
    if xs.length ≥ 3 && xs.any (·.text == "?") then
      return ← Decision.conditional (read c) xs
    if Decision.tagged xs then return ← Decision.result c (read c) xs
    -- A fallback consumes the whole right expression. A postfix
    -- operator followed by a binary operator belongs to its operand.
    if xs.length ≥ 3 && xs.any Results.keyword then
      if let some v := Results.scalar c (read c) xs then return v
      guard (!xs.any (·.text == "or_else"))
    if let some (_,i) := weakest xs then
      return ← Decision.operation c (Results.ungrouped c (read c)) xs i
    let head::rest := xs | none
    if let tag::callee::more := rest then
      if head.text == "#" then
        guard (head.site.2.2 == tag.site.2.1)
        let site ← region xs
        let subject := callee::more
        let call := match subject with
          | [key,group] => key.id && group.text == "("
          | [pkg,dot,key,group] => pkg.id && dot.text == "." && key.id && group.text == "("
          | _ => false
        guard (call || (tag.text == "runtime" && callee.text == "(" && more.isEmpty))
        let value ← read c subject
        let some ty := value.ty | none
        if tag.text == "runtime" then return {value with code := [.retained site value.code]}
        guard (tag.text == "run" && ty.plain)
        return ⟨some ty,[.required site ty false value.code],false⟩
    if head.text == "-" || head.text == "+" then
      if let some k := c.constant xs then return ← materialize k
      let v ← read c rest
      guard (v.ty == some .int && !v.untyped)
      if head.text == "+" then return v
      return ⟨some .int,.push (.number 0) :: (v.code ++ [.binary .sub]),false⟩
    if head.text == "!" then
      let v ← read c rest
      guard (v.ty == some .bool)
      return ⟨some .bool,v.code ++ [.negate],false⟩
    if rest.length != 1 && (head.text == "[" || head.text == "set" || head.text == "map") then
      if (Gather.destination xs).isSome then return ← Gather.build read c xs
    if rest.isEmpty then
      if head.text == "(" then return ← read c head.body
      if Interpolation.tagged head then return ← formatted (read c) head
      return ← atom c head
    if let [dot,key] := rest then
      if dot.text == "." && head.id && key.id then
        if let some z := c.catalogue.constants.lookup (head.text ++ "." ++ key.text) then
          return ← materialize z
    if let [_,_,_] := rest then
      let p ← region xs
      if let some access := Zip.address c (read c) p xs then
        return ⟨some .int,access ++ [.load p],false⟩
    if let final::prior := rest.reverse then
      if final.text == "{" then
        return ← literal c (read c) (head::prior.reverse) final.body
      if final.text == "[" then
        return ← subscript c (read c) (span head.site final.site) (head::prior.reverse) final.body
      if let sep::left := prior then
        if sep.text == "." then
          return ← selectField c (← read c (head::left.reverse)) final
    if let [dot,field,group] := rest then
      guard (dot.text == "." && field.id && head.id && group.text == "(" &&
        (c.locals.lookup head.text).isNone)
      let name := head.text ++ "." ++ field.text
      let p := span head.site group.site
      if let some h := c.globals.lookup name then
        return ← namedCall c (read c) h name p (arguments group.body)
      if Service.visible c .basic (some head.text) field.text then
        return ← Service.basicCall c (read c) (some head.text) field.text p (arguments group.body)
      return ← Service.formatCall c (read c) (some head.text) field.text p (arguments group.body)
    let [arg] := rest | none
    let p := span head.site arg.site
    guard (head.text != "main" && arg.text == "(")
    if head.text == "int" then
      if let [x] := arg.body then
        let v ← c.locals.lookup x.text
        guard (v.ty == .int)
        return ⟨some .int,v.read x.site,false⟩
      let [x,dot,field] := arg.body | none
      guard (dot.text == "." && field.text == "line")
      let v ← atom c x
      guard (v.ty == some (.info .position))
      return ⟨some .int,v.code ++ [.project ⟨"line",0,.int⟩],false⟩
    if head.text == "len" then
      if let some v := Zip.length c arg.body then return v
      if let some z := c.constant xs then return ← materialize z
      let value ← read c arg.body
      if value.ty == some (.info .text) then
        return ⟨some .int,value.consume [.format (.length p)],false⟩
      if let some (.table k) := value.ty then
        return ⟨some .int,value.code ++ [.gather p (.count k)],false⟩
      guard (value.ty == some .slice)
      return ⟨some .int,value.code ++ [.measure],false⟩
    if (c.globals.lookup head.text).isNone && ["min","max"].contains head.text then
      return ← Decision.extrema c (read c) head.text arg.body
    if let some h := c.globals.lookup head.text then
      return ← namedCall c (read c) h head.text p (arguments arg.body)
    if head.text == "string" then
      if let some z := c.constant xs then return ← materialize z
      let underlying ← read c arg.body
      guard (underlying.ty == some (.info .text))
      return underlying
    if Service.visible c .basic none head.text then
      return ← Service.basicCall c (read c) none head.text p (arguments arg.body)
    if Service.visible c .format none head.text then
      return ← Service.formatCall c (read c) none head.text p (arguments arg.body)
    let base ← read c [head]
    let some (.callback a) := base.ty | none
    let args ← if a.inputs.any (fun t => t.type.capture.isSome) then
        captured c (read c) head.text p (arguments arg.body)
          (a.inputs.map fun t => ("",t.type)) []
      else (arguments arg.body).mapM (read c)
    return ← invoke c p base args

-- The bound measures recursion of the syntax reader. Exhaustion leaves
-- the input unsettled. It never produces a diagnostic or a runtime stop.
def expr (c : Check) : Nat → List Node → Option Expr
  | 0,_ => none
  | n+1,xs => exprLayer (fun d => expr d n) c xs

theorem order (c : Check) (n : Nat) (f args : Node) (h : Header)
    (ok : f.text != "main") (ordinary : f.text ≠ "len") (nonCast : f.text ≠ "int") (grouped : args.text = "(")
    (key : weakest [f,args] = none) (normal : f.text ≠ "!") (noSign : f.text ≠ "-" ∧ f.text ≠ "+")
    (lookup : c.globals.lookup f.text = some h) (effects : !c.here.pureFn || h.pureFn)
    {actual} (bound : actuals c (expr c n) h (arguments args.body) = some actual)
    (monomorphic : h.poly = false) (standard : h.extended = false)
    (types : actual.map Expr.ty = h.params.map fun b => some b.2.ty) :
    expr c (n+1) [f,args] =
    some (propose (span f.site args.site) h.pureFn h.result
      (callCode actual (.call (span f.site args.site) h.symbol actual.length))) := by
  rw [expr,exprLayer]
  simp at effects
  have ordinaryHeader : h.dependent = none := by
    simpa [Header.poly] using (show h.dependent.isSome = false from
      (Bool.or_eq_false_iff.mp monomorphic).2)
  simp [Choice.tagged,Decision.tagged,key,normal,noSign.1,noSign.2,grouped,ordinary,ok,
    namedCall,nonCast,standard,ordinaryHeader,application,monomorphic,lookup,effects,bound,types,guard]

end Production.Standard.Calls
