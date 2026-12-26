import P3GeneralSourceBindings

namespace Production.Standard.General.Source.Raw.Body
open PartC (Site Callee)
open ThorFrontParse (Tree)
open Sequence.Fold Control Equations Resolved.Core
set_option autoImplicit false

variable {c : Context}

def location (c : Context) (t : Tree) (k : Callee) (ty : Ground) : Option (Piece c) := do
  let code ← Layout.compose [c.head.key] (site c.unit t) (.inheritOdin .lookup) []
    [(ty,.place true true)] (fun env _ _ =>
      match Resolved.read env.locals k with
      | some x => values [x]
      | none => Resolved.malformed "destination outside scope")
  return ⟨code,[],false,false,[],[],.value (site c.unit t) (.input k ty)⟩

-- Write permission belongs to the selected declaration. An immutable
-- local cannot acquire the rights of an outer mutable namesake.
def destination (c : Context) (env : Lexical) (t : Tree) : Option (Ground × Piece c) := do
  let x ← expression c env t
  let ty ← x.known
  guard (x.indirect || x.root?.any env.writable.contains)
  let plan ← place c (site c.unit t) x [(ty,.place true true)]
  return (ty,if x.indirect then plan.mark [.write] else plan)

theorem writable {env t x a} (chosen : destination c env t = some (x,a)) :
    ∃ expr, expression c env t = some expr ∧ expr.known = some x ∧
      ((expr.indirect = true ∧ ∀ u ∈ a.uses, u.sinks = [.write]) ∨
        ∃ k, expr.root? = some k ∧ k ∈ env.writable) := by
  simp only [destination,Bind.bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq] at chosen
  obtain ⟨op,hit,ty,known,_,perm,plan,_,rfl,rfl⟩ := chosen
  refine ⟨op,hit,known,?_⟩
  cases h : op.indirect
  · right
    cases k : op.root? <;> simp [h,k,guard] at perm
    exact ⟨_,rfl,perm⟩
  · left
    simp [Piece.mark]

def writeAt (c : Context) (env : Lexical) (t : Tree) : Option (Piece c) := do
  let lhs ← group t "lhs"
  let rhs ← group t "rhs"
  let mask := lhs.map Opt.plainBlank
  let targets ← if mask.contains true then do
      guard ((header t).op == "=")
      let inferred ← rhs.mapM fun x => do (← expression c env x).inferred
      guard (inferred.flatten.length == lhs.length)
      (lhs.zip inferred.flatten).mapM fun (x,ty) => do
        if !Opt.plainBlank x then return ← destination c env x
        let hole ← node c x (.inheritOdin .lookup) [] (fun _ => values [.discard])
          false false [(ty,.place true true)]
        return (ty,hole)
    else lhs.mapM (destination c env)
  let p := site c.unit t
  -- Exact result storage cannot be replaced during unwinding under
  -- the ordinary saved-value rule. Leave such a body open.
  if env.deferred then
    for (ty,target) in targets do
      if (numberKind ty).isSome then
        guard (!target.uses.any fun u =>
          u.operand.root?.any fun k => c.head.outputs.any fun f => f.binder.any (·.2 == k.1))
  let types := targets.map fun (ty,_) => (ty,Wiring.Role.value)
  let sinks ← targets.mapM fun (ty,target) => do
    if Types.pointerBearing env.atUse ty then
      -- Indirect replacement of reference-bearing contents also needs
      -- a lifetime for the destination beyond the current activation.
      if target.uses.isEmpty then return Sink.ignore
      let [u] := target.uses | none
      guard (!u.operand.indirect)
      return Sink.replace (← u.operand.root?)
    match ty with
    | .native "string" | .slice _ | .dynamic _ =>
      if target.uses.isEmpty then return Sink.ignore
      let [u] := target.uses | none
      return Sink.replace (← u.operand.root?)
    | _ => return Sink.ignore
  if (header t).op == "=" then
    if let [term] := rhs then
      if let some whole@(.choice shape args _) := expression c env term then
        if shape.rows.any (fun row => match row.2 with | .keep => true | _ => false) then
          let ks := [c.head.key]
          let dst := targets.map Prod.snd
          let plans ← Operand.masked shape mask (args.map fun arg mask =>
            Operand.receiving ks arg (Operand.placeAt (files := c.src.files.map Prod.fst)
              (cmd := c.cmd) ks arg mask))
          let code ← Operand.choicePlan ks shape types plans (dst.map Piece.code)
          let code ← Operand.enclose ks (site c.unit term) whole code
          return ⟨code,dst.flatMap Piece.targets ++ whole.targets,false,false,
            dst.flatMap Piece.tests,dst.flatMap Piece.uses ++ [⟨whole,[],sinks,site c.unit term,code.transfers,false,none⟩],.unknown⟩
  let args := routeResults (← distribute c env rhs types mask) sinks
  if (header t).op == "=" then
    node c t (.inheritOdin .operation) (targets.map Prod.snd ++ args) (fun ts =>
      assign (Slot.write p) (ts.take targets.length) (ts.drop targets.length))
      -- A blank is not a storage location. Keep every RHS effect,
      -- including calls, and use the ordinary discard rule for its pack.
      (actions := if mask.all id then .block p (args.map fun a => .discard a.actions)
                  else .store p (targets.map (·.2.actions)) (args.map Piece.actions))
  else
    let [(ty,target)] := targets | none
    let [arg] := args | none
    let spelling := (header t).op
    guard (spelling.endsWith "=")
    let symbol := (spelling.dropEnd 1).toString
    guard (["+", "-", "*", "/", "%", "%%", "**", "&", "|", "&~", "~", "<<", ">>"].contains symbol)
    let rhsValue := arg.uses.head?.bind fun u => u.operand.scalar
    let .strict action := (← binaryAt p symbol ty rhsValue).action | none
    let rule := if (numberKind ty).isSome then Source.Rule.extension "number-big"
      else .inheritOdin .operation
    node c t rule [target,arg] (fun
      | [addr,value] => .bind addr fun dst =>
        .bind (operations.prim p .load dst) fun old =>
          .bind value fun vs =>
            .bind (operations.prim p action (old ++ vs)) (commit (Slot.write p) dst)
      | _ => Resolved.malformed "compound assignment arity")
      -- For a scalar update the destination, operand order and rights
      -- are the same as a store. Keep the old value in runtime arithmetic.
      (actions := if ty == .native "int" then .store p [target.actions] [arg.actions] else .unknown)

-- Follow only inline storage and slice views. Crossing a pointer
-- dereference or taking the visible part of a dynamic allocation
-- starts a distinct permission question. A slice subscript cannot
-- use the binding of its index expression as the storage owner.
def storageRoot : Operand → Option Callee
  | .input k _ => some k
  | .series ⟨_,.element ..,_⟩ _ (base::_)
  | .series ⟨_,.project ..,_⟩ _ (base::_)
  | .series ⟨_,.view ..,_⟩ _ (base::_) => storageRoot base
  | _ => none

def frozenAt (c : Context) (bs : Lexical) (x : Tree) : Option Cause := do
  guard (!Opt.plainBlank x)
  let op ← expression c bs x
  let k ← storageRoot op
  guard (bs.frozen.contains k)
  return ⟨"check","binding-immutable",site c.unit x,[k.1]⟩

def forbidden (c : Context) (bs : Lexical) (t : Tree) : Option Cause := do
  guard (!bs.frozen.isEmpty)
  (← group t "lhs").findSome? (frozenAt c bs)

def assignment (c : Context) (bs : Lexical) (t : Tree) : Attempt (Piece c) :=
  match forbidden c bs t with
  | some cause => throw (Sum.inl cause : Stop)
  | none => writeAt c bs t

theorem denial {bs t e} :
    (assignment c bs t).run = some (.error (.inl e)) ↔ forbidden c bs t = some e := by
  unfold assignment
  cases forbidden c bs t with
  | some fault => change some (Except.error (.inl fault) : Except Stop (Piece c)) = _ ↔ _; simp
  | none =>
    change ((writeAt c bs t).map Except.ok : Option (Except Stop (Piece c))) = _ ↔ _
    cases writeAt c bs t <;> simp

theorem written {bs t r} :
    (assignment c bs t).run = some (.ok r) ↔
      forbidden c bs t = none ∧ writeAt c bs t = some r := by
  unfold assignment
  cases forbidden c bs t with
  | some fault => change some (Except.error (.inl fault) : Except Stop (Piece c)) = _ ↔ _; simp
  | none =>
    change ((writeAt c bs t).map Except.ok : Option (Except Stop (Piece c))) = _ ↔ _
    cases writeAt c bs t <;> simp


end Production.Standard.General.Source.Raw.Body
