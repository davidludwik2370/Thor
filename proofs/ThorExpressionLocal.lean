import ThorExpressionLink

/- Local syntax adapter. Keep contextual typing on the *source* side.
   The target no longer has a scope, source tree or spelling to look up.
   Later stages can plug in additional resolved terms via the same Link. -/
namespace ThorExpressionLocal
open ThorFrontInfer (Ty underlying)
open ThorLocalTyping
open ThorInput (Bytes)
open ThorExpressions
open ThorExpressionLink (Context Inputs Outputs front back translate shape)
open ThorExpressionOps (Op Word)
open ThorCompositionPilot (World pos key word)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

abbrev Term := Source Inputs

def extra (raw : Bytes) : Operators
  | .op "Unary" op _,[m] => do
    let t ← single m
    if op == "!" && t == boolean then return .values [t]
    if op == "~" && integerType t then return .values [t]
    if (op == "+" || op == "-") && numberType t then return .values [t]
    none
  | .op "Ternary" _ _,[l,g,r] | .op "WhenExpr" _ _,[l,g,r] => do
    guard ((← single g) == boolean)
    return .values [← promote (← single l) (← single r)]
  | .op "OrElse" _ _,[.values ts,f] => do
    guard (ts.getLast? == some boolean && !ts.dropLast.isEmpty)
    guard (compatible ts.dropLast (← results false f))
    return .values ts.dropLast
  | .op "OrPanic" _ _,[.values ts] | .op "OrReturn" _ _,[.values ts]
  | .op "OrBranch" _ _,[.values ts] => do
    guard (ts.getLast? == some boolean && !ts.dropLast.isEmpty)
    return .values ts.dropLast
  | .op "Binary" "..<" _,[l,r] | .op "Binary" "..=" _,[l,r] => do
    return .values [.wrap "@interval" (← promote (← single l) (← single r))]
  | .op "Binary" "in" _,[x,y] | .op "Binary" "not_in" _,[x,y] => do
    let .wrap k elem := underlying (← single y) | none
    if k == "@interval" then
      let _ ← promote (← single x) elem
    else guard (k.startsWith "[" && accepts elem (← single x))
    return .values [boolean]
  | k,ms => rules raw k ms

def bin : String → Option ThorScalarOps.Binary
  | "+" => some .add | "-" => some .sub | "*" => some .mul
  | "/" => some .div | "%" => some .rem | "%%" => some .mod
  | "**" => some .pow | "<<" => some .left | ">>" => some .right
  | "&" => some .band | "|" => some .bor | "~" => some .xor
  | "&~" => some .clear | _ => none

def comparison : String → Option ThorValues.Compare
  | "==" => some .eq | "!=" => some .ne | "<" => some .lt
  | "<=" => some .le | ">" => some .gt | ">=" => some .ge | _ => none

def num (raw : Bytes) : Expr → Option Int
  | .form (.op "Literal" "integer" r) [] => do
    let .natural n ← literal raw "integer" r | none
    return n
  | .form (.op "Paren" _ _) [a] | .form (.op "Unary" "+" _) [a] => num raw a
  | .form (.op "Unary" "-" _) [a] => do return -(← num raw a)
  | .form (.op "Binary" op _) [l,r] => do
    ThorExpressionOps.exactBinary (← bin op) (← num raw l) (← num raw r)
  | _ => none

-- The literal adapter consumes unescaped source bytes. Other strings
-- enter the resolved algebra after escape decoding or constant evaluation.
def textToken (raw : Bytes) (r : ThorIndexRoute.Span) : Option (List Int) := do
  let 34::cs := (raw.drop r.1).take (r.2-r.1) | none
  guard (cs.getLast? == some 34 && !cs.dropLast.contains 92 && !cs.dropLast.contains 34)
  return cs.dropLast.map Int.ofNat

def isTextLiteral : Expr → Bool
  | .form (.op "Literal" "string" _) [] => true
  | .form (.op "Paren" _ _) [a] => isTextLiteral a
  | _ => false

def app (op : Op) (xs : Term) : Term := .apply (.inl op) xs
def literalAt (w : Word) (dst : Ty) (v : Int) : Option Term := do
  return app (← ThorExpressionOps.constant w dst v) (.values [])

def typeAt (raw : Bytes) (s : Scope) (e : Expr) : Option Ty := do
  single (← infer (extra raw) s e).meaning

def align (w : Word) (raw : Bytes) (s : Scope) (dst : Ty) (e : Expr) (x : Term) :
    Option Term := do
  let t ← typeAt raw s e
  if t == dst then return x
  guard (t == intLiteral)
  let n ← num raw e
  if (ThorScalarOps.format dst).isSome then return app (.toFloat t dst) x
  let _ ← ThorExpressionOps.constant w dst n
  return app (.implicitInt t dst) x

-- Operands are always stored in textual evaluation order. In particular
-- swapping count and string at the value layer never swaps their effects.
def binary (w : Word) (raw : Bytes) (s : Scope) (op : String) (l r : Expr)
    (x y : Term) : Option Term := do
  let lt ← typeAt raw s l
  let rt ← typeAt raw s r
  if op == "&&" || op == "||" then
    guard (lt == boolean && rt == boolean)
    return .short (op == "||") x y
  if op == "in" || op == "not_in" then
    let .wrap k t := underlying rt | none
    guard (k.startsWith "[" && (ThorScalarOps.width w t).isSome)
    return app (.has t rt (op == "not_in")) (.pair (← align w raw s t l x) y)
  if op == "++" then
    let t ← concatenate lt rt
    let .wrap _ e := underlying t | none
    guard ((ThorScalarOps.width w e).isSome)
    return app (.concat lt rt t 1) (.pair x y)
  if op == "*" && (isTextLiteral l || isTextLiteral r) then
    let first := isTextLiteral r
    let count := if first then lt else rt
    guard (integerType count && (num raw (if first then l else r)).any (· ≥ 0))
    return app (.repeatString (if first then rt else lt) count (16*1024*1024) first) (.pair x y)
  if op == "<<" || op == ">>" then
    let m ← ThorScalarOps.width w lt
    guard (m.bits > 0)
    if rt == intLiteral then
      guard ((← num raw r) ≥ 0)
    else
      let count ← ThorScalarOps.width w rt
      guard (!count.signed)
    return app (.binary lt rt (← bin op)) (.pair x y)
  let t ← promote lt rt
  let args := Source.pair (← align w raw s t l x) (← align w raw s t r y)
  if op == "+" && isTextLiteral l && isTextLiteral r then return app (.stringPlus t) args
  if op == "**" && (ThorScalarOps.format t).isSome then return app (.fpow t) args
  if let some rel := comparison op then
    guard (t == intLiteral || (ThorScalarOps.width w t).isSome ||
      (t == boolean && (op == "==" || op == "!=")))
    return app (.relation t rel) args
  guard ((ThorScalarOps.width w t).isSome)
  return app (.binary t t (← bin op)) args

def argument (w : Word) (raw : Bytes) (s : Scope) (xs : Shape) (e : Expr) (x : Term) :
    Option Term := do
  if let [t] := xs then align w raw s t e x else some x

def interval (w : Word) (raw : Bytes) (s : Scope) (closed neg : Bool)
    (a l r : Expr) (value left right : Term) : Option Term := do
  let t ← promote (← typeAt raw s a) (← promote (← typeAt raw s l) (← typeAt raw s r))
  guard (t == intLiteral || (ThorScalarOps.width w t).isSome)
  let one ← align w raw s t a value
  let lo ← align w raw s t l left
  let hi ← align w raw s t r right
  return app (.interval t closed neg) (.pair one (.pair lo hi))

def read (c : Context) (raw : Bytes) (s : Scope) : Expr → Option Term
  | .ref id => do
    let (site,.values [t]) ← resolve s id.1 | none
    if t == word then
      let x := ThorTyped.Source.Expr.use (key site)
      guard (ThorTyped.Source.infer c.cfg c.api x == some .int)
      return .apply (.inr (.inl x)) (.values [])
    return .apply (.inr (.inr ⟨pos s (id.2,id.2+id.1.utf8ByteSize),key site,⟨[],[t]⟩⟩)) (.values [])
  | .form (.op "Literal" "string" r) [] => do
    return .values [⟨.atom "string" true,← textToken raw r⟩]
  | .form (.op "Literal" "integer" r) [] => do
    let .natural n ← literal raw "integer" r | none
    literalAt c.cfg.word intLiteral n
  | .form (.op "Paren" _ _) [a] => read c raw s a
  | .form (.op "Unary" op r) [a] => do
    if let some n := num raw (.form (.op "Unary" op r) [a]) then
      return ← literalAt c.cfg.word intLiteral n
    let x ← read c raw s a
    if op == "!" then return app .negateBool x
    let t ← typeAt raw s a
    guard ((ThorScalarOps.width c.cfg.word t).isSome && ["~","-","+"].contains op)
    return app (.unary t (if op == "~" then .complement else if op == "-" then .neg else .plus)) x
  | .form (.op "Binary" "in" _) [a,.form (.op "Binary" "..<" _) [l,r]] => do
    interval c.cfg.word raw s false false a l r
      (← read c raw s a) (← read c raw s l) (← read c raw s r)
  | .form (.op "Binary" "in" _) [a,.form (.op "Binary" "..=" _) [l,r]] => do
    interval c.cfg.word raw s true false a l r
      (← read c raw s a) (← read c raw s l) (← read c raw s r)
  | .form (.op "Binary" "not_in" _) [a,.form (.op "Binary" "..<" _) [l,r]] => do
    interval c.cfg.word raw s false true a l r
      (← read c raw s a) (← read c raw s l) (← read c raw s r)
  | .form (.op "Binary" "not_in" _) [a,.form (.op "Binary" "..=" _) [l,r]] => do
    interval c.cfg.word raw s true true a l r
      (← read c raw s a) (← read c raw s l) (← read c raw s r)
  | .form (.op "Binary" op p) [l,r] => do
    if let some n := num raw (.form (.op "Binary" op p) [l,r]) then
      return ← literalAt c.cfg.word intLiteral n
    binary c.cfg.word raw s op l r (← read c raw s l) (← read c raw s r)
  | .form (.op "Ternary" _ _) [l,g,r] | .form (.op "WhenExpr" _ _) [l,g,r] => do
    let t ← promote (← typeAt raw s l) (← typeAt raw s r)
    return .choose (← read c raw s g)
      (← align c.cfg.word raw s t l (← read c raw s l))
      (← align c.cfg.word raw s t r (← read c raw s r))
  | .form (.op "Index" op r) [l,a] => do
    let x ← ThorCompositionPilot.read raw s (.form (.op "Index" op r) [l,a])
    guard (ThorTyped.Source.infer c.cfg c.api x == some .int)
    return .apply (.inr (.inl x)) (.values [])
  | .form (.op "Call" op r) [.ref id,a] => do
    let (site,m) ← resolve s id.1
    if let .typeOf t := m then
      let u ← typeAt raw s a
      let x ← read c raw s a
      if u == intLiteral then return ← align c.cfg.word raw s t a x
      guard ((ThorScalarOps.width c.cfg.word u).isSome)
      if (ThorScalarOps.format t).isSome then return app (.toFloat u t) x
      guard ((ThorScalarOps.width c.cfg.word t).isSome)
      return app (.cast u t) x
    let .function ins outs := m | none
    if ins == [word] && outs == [word] then
      if let some x := ThorCompositionPilot.read raw s (.form (.op "Call" op r) [.ref id,a]) then
        guard (ThorTyped.Source.infer c.cfg c.api x == some .int)
        return .apply (.inr (.inl x)) (.values [])
    let xs ← argument c.cfg.word raw s ins a (← read c raw s a)
    return .apply (.inr (.inr ⟨pos s r,key site,⟨ins,outs⟩⟩)) xs
  | .form (.op "Call" _ r) [.ref id] => do
    let (site,.function [] outs) ← resolve s id.1 | none
    return .apply (.inr (.inr ⟨pos s r,key site,⟨[],outs⟩⟩)) (.values [])
  | .form (.op "OrElse" _ _) [a,b] => do
    let .values ts := (← infer (extra raw) s a).meaning | none
    return .recover ⟨boolean,false,none⟩ (← read c raw s a)
      (← argument c.cfg.word raw s ts.dropLast b (← read c raw s b))
  | .form (.op k _ p) [a] => do
    guard (["OrPanic","OrReturn","OrBranch"].contains k)
    let .values ts := (← infer (extra raw) s a).meaning | none
    return .recover ⟨boolean,false,some (3*p.1 + if k == "OrPanic" then 0 else if k == "OrReturn" then 1 else 2)⟩ (← read c raw s a)
      (.values (ts.dropLast.map fun t => ⟨t,[]⟩))
  | _ => none



-- A local fact alone is insufficient. The resolved operand must also
-- have the requested result vector, with no missing or surplus entries.
def check (c : Context) (raw : Bytes) (s : Scope) (flag : Bool) (e : Expr) : Bool :=
  match read c raw s e,infer (extra raw) s e with
  | some x,some fact =>
    match results flag fact.meaning with
    | some ts => shape (front c).signatureOf x == some ts
    | none => false
  | _,_ => false

def family (c : Context) (raw : Bytes) (s : Scope) (emit : ThorCompositionPilot.Emitter) :=
  ThorExpressions.family (front c) (back c) (translate emit) c.exit (read c raw s)

open ThorComposition
open ThorLocalHistory (History)
open ThorLocalSource (Declaration Source)
open ThorFrontGrammar (Stop)
open ThorLocalNative (markers)
open ThorLocalAccess (Admitted)
open ThorLocalEmission (Preservation)

theorem accepted {c raw flag e} {i : ThorLocalHistory.Inputs} (ops : i.ops = extra raw)
    (h : check c raw i.scope flag e = true) :
    Supports (front c).signatureOf (read c raw i.scope) i flag e := by
  unfold check at h
  split at h
  · rename_i x fact hx hf
    split at h
    · rename_i ts ht
      exact ⟨x,fact,ts,hx,(inferExact ..).mp (ops.symm ▸ hf),ht,
        ThorExpressionLink.derived (beq_iff_eq.mp h)⟩
    · contradiction
  · contradiction

variable {i : ThorLocalHistory.Inputs}

theorem composed {child w k start before ts tok tail it sep o batch emit} {c : Context}
    (inputAt : child w k = i) (on : ThorLocalHistory.enabled w i = true)
    (atDecl : k.skip = before.length)
    (src : ThorLocalSource.Source w.source start (before ++ (ts ++ tok::tail)))
    (dec : Declaration {} ts it sep) (stop : Stop tok)
    (ad : Admitted i.ops i.accepts i.layout i.scope i.store i.other (parts it.tree)
      (ThorLocalAccess.frozen it) o batch) (past : History)
    (ops : i.ops = extra w.source) (bridge : ThorCompositionPilot.Bridge c.cfg emit)
    (all : ∀ e ∈ (parts it.tree).initializers, check c w.source i.scope (mode it o) e = true) :
    ∃ p dst cs, ThorLocalHistory.after child past w k = .active (some p) ∧
      p.item = it ∧ p.obs = o ∧ p.batch = batch ∧
      build (family c w.source i.scope emit) (ThorLocalHistory.after child past w k) =
        some ⟨p.output,o,batch,cs⟩ ∧
      Preservation w.source ts it p.output dst ((markers ts).map Prod.fst) i.ops i.accepts i.scope o ∧
      Admitted i.ops i.accepts i.layout i.scope i.store i.other (parts dst.tree)
        (ThorLocalAccess.frozen it) o batch ∧
      Composed (domain World) i (family c w.source i.scope emit)
        it o p.output ((markers ts).map Prod.fst) cs := by
  have each : ∀ e ∈ (parts it.tree).initializers, Ready (domain World) i (mode it o)
      (family c w.source i.scope emit) e := by
    intro e mem
    obtain ⟨fs,access⟩ := availableFlows ad mem
    exact ready (ThorExpressionLink.link c bridge) c.exit (accepted ops (all e mem)) access
  obtain ⟨p,dst,cs,got,item,obs,store,pr,stat,ok⟩ :=
    history inputAt on atDecl src dec stop ad past each
  exact ⟨p,dst,cs,got,item,obs,store,delivered got item obs store ok,pr,stat,ok⟩

end ThorExpressionLocal
