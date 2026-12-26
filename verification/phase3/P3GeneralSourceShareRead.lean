import P3GeneralSourceShareTypes

namespace Production.Standard.General.Source.Raw.Sharing
open PartC (Site Callee)
open ThorFrontParse (Tree)
open Body
set_option autoImplicit false

-- The projection retains ordinary typed operands. Binding a handle is
-- a separate case because an inline copy must share a ticket, whereas
-- calling retain requests a different ticket. A plan for a defer keeps
-- the lexical location and delays evaluation of the entire expression.
abbrev Locals := List (Callee × TypeOf)

inductive Step (c : Context) where
  | localValue (key : Callee) (ty : TypeOf)
  | ordinary (p : Site) (ty : Ground) (part : Piece c)
  | service (p : Site) (call : Call) (positions : List Nat)

structure Expr (c : Context) where
  steps : List (Step c)
  output : Option TypeOf

inductive Part (c : Context) where
  | ordinary (p : Site) (value : Operand)
  | resolved (plan : Expr c)

variable {c : Context}

def Part.type : Part c → Option TypeOf
  | .ordinary _ v => do
    let [t] ← v.inferred | none
    return .value t
  | .resolved e => e.output

def Part.supply (ty : TypeOf) : Part c → Option (List (Step c))
  | .ordinary p x => do
    let .value t := ty | none
    return [.ordinary p t (← place c p x [(t,.value)])]
  | .resolved e => do
    guard (e.output == some ty)
    return e.steps

def useLocal (c : Context) (env : Lexical) (vars : Locals) (t : Tree) : Option Callee := do
  let .inr e ← binding c.src c.answers c.unit t env.frames | none
  let key := (e.site,c.head.key.2)
  guard (vars.lookup key).isSome
  return key

def service (c : Context) (env : Lexical) (t : Tree)
    (xs : Parts (Option (Part c))) : Option (Expr c) := do
  let name ← Service.memberName c env t .shared
  let args ← Service.associate c.unit t (labels name)
  let raw ← named t xs "args"
  let first ← args.positions.findIdx? (· == 0)
  let call ← choose name (← (← raw[first]?).type)
  let inputs ← (raw.zip args.positions).mapM fun (x,i) => do
    let want ← call.inputs[i]?
    x.supply want
  guard (call.inputs.length == raw.length && raw.length == args.positions.length)
  return ⟨inputs.flatten ++ [.service (site c.unit t) call args.positions],call.output⟩

theorem fromLibrary {env t xs plan} (ok : service c env t xs = some plan) :
    ∃ f e name, child t "callee" = some f ∧
      binding c.src c.answers c.unit f env.frames = some (.inr e) ∧
      e.site ∉ declarations c.src ∧ e.site = ("thor:shared/" ++ name,0,0) := by
  obtain ⟨n,member,_⟩ := Option.bind_eq_some_iff.mp ok
  change Service.memberName c env t .shared = some n at member
  simp only [Service.memberName,Bind.bind,Option.bind_eq_some_iff,Option.pure_def] at member
  obtain ⟨_,_,key,identified,m,atKey,_⟩ := member
  obtain ⟨f,e,read,ref,outside,fixed⟩ := Operand.boundService identified
  unfold Reference.Surface.Opened.unique at atKey
  split at atKey
  · rename_i first items
    have mem := (List.mem_filter.mp (show first ∈
        Service.Library.shared.exports.contents.active.filter (·.site == (key,0,0)) by
          rw [items]; exact List.mem_cons_self))
    have same := beq_iff_eq.mp mem.2
    have h : first.site = ("thor:shared/" ++ first.name,0,0) := by
      have hi := mem.1
      change first ∈ (List.map _ _) at hi
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi
      rfl
    exact ⟨f,e,first.name,read,ref,outside,fixed.trans (same.symm.trans h)⟩
  · contradiction

def resolve (c : Context) (env : Lexical) (vars : Locals)
    (t : Tree) (xs : Parts (Option (Part c))) : Option (Part c) := do
  match (header t).kind with
  | "FieldValue" => return ← role t xs "value"
  | "Paren" => return ← role t xs "expr"
  | "Ident" =>
    if let some k := useLocal c env vars t then
      let ty ← vars.lookup k
      return .resolved ⟨[.localValue k ty],some ty⟩
  | "Call" =>
    if (Service.memberName c env t .shared).isSome then
      return .resolved (← service c env t xs)
  | _ => pure ()
  return .ordinary (site c.unit t) (← Body.expression c env t)

def read (c : Context) (env : Lexical) (vars : Locals) (t : Tree) : Option (Expr c) := do
  let part ← fold (resolve c env vars) t
  match part with
  | .resolved x => pure x
  | .ordinary .. => do
    let ty ← part.type
    return ⟨← part.supply ty,some ty⟩

end Production.Standard.General.Source.Raw.Sharing
