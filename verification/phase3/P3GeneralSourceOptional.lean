import P3GeneralSourcePatterns
import P3GeneralOption

/- A resolved optional operand always has a producer. The failure
   continuation retains its lexical destination and its source site.
   The direct scalar rules have Boolean status and no owned values. -/
namespace Production.Standard.General.Source.Raw.Opt
open PartC (Site Callee)
open Control Equations Resolved.Core
set_option autoImplicit false

structure Scope where
  head : Option (Linking.Head Ground) := none
  deferred : Bool := false
  leave : Option Site := none
  again : Option Site := none

inductive Action where
  | fallback (atValue : Site)
  | slots (atValues : List (Option Site))
  | panic (expression caller : String)
  | early (prior : List ((Callee × Ground) ⊕ Item)) (last : Option Callee)
  | leave (target : Site)
  | again (target : Site)

structure Shape where
  atUse : Site
  origin : Site
  payload : List Ground
  failure : Action

def Shape.result (s : Shape) : Wiring.Pack := s.payload.map fun t => (t,.value)
def Shape.source (s : Shape) : Wiring.Pack := s.result ++ [(ScalarOp.boolean,.value)]

def Shape.rule (s : Shape) : Source.Rule :=
  match s.failure with
  | .slots .. => .extension "optional-list"
  | .panic .. => .extension "optional-panic"
  | _ => .inheritOdin .branch

-- A mask is supplied only by an assignment or binding. A fallback
-- call provides its entire result pack, independently of blank slots.
def Shape.ports (s : Shape) (mask : List Bool) : Option (List (Site × Wiring.Pack)) := do
  let all := s.result
  let first := (s.origin,s.source)
  match s.failure with
  | .fallback p => return [first,(p,all)]
  | .slots ps =>
    let discard := if mask.isEmpty then List.replicate all.length false else mask
    guard (ps.length == all.length)
    let written := ps.zipWith (fun p t => p.map fun _ => t) all
    guard (Optional.matchesMask all discard written)
    return first :: ((ps.zip all).filterMap fun (k,t) => k.map (·,[t]))
  | _ => return [first]

-- The masked holes consume no term. A blank on failure is also
-- ignored by the ordinary destination rule on success.
def fill : List (Option Site) → List (Term Item) → Option (List (Option (Term Item)))
  | [],[] => some []
  | none::ps,xs => (fill ps xs).map (none :: ·)
  | some _::ps,x::xs => (fill ps xs).map (some x :: ·)
  | _,_ => none

theorem slots {ps xs out} (ok : fill ps xs = some out) :
    out.map Option.isSome = ps.map Option.isSome ∧ out.filterMap id = xs := by
  induction ps generalizing xs out with
  | nil => cases xs <;> simp_all [fill]
  | cons p ps ih =>
    cases p with
    | none =>
      simp only [fill,Option.map_eq_some_iff] at ok
      obtain ⟨us,h,rfl⟩ := ok
      simp [ih h]
    | some p =>
      cases xs with
      | nil => contradiction
      | cons x xs =>
        simp only [fill,Option.map_eq_some_iff] at ok
        obtain ⟨us,h,rfl⟩ := ok
        simp [ih h]

def status : Optional.Status Item := .boolean fun x => operations.truth [x]

def saved (p : Site) (env : Layout.Activation Item) : (Callee × Ground) ⊕ Item → Term Item
  | .inr v => values [v]
  | .inl (k,ty) => match Resolved.read env.locals k with
    | some slot => Slot.read p ty slot
    | none => Resolved.malformed "missing named result"

def publish (p : Site) (env : Layout.Activation Item) (last : Option Callee) (v : Item) : Term Item :=
  match last with
  | none => skip
  | some k => match Resolved.read env.locals k with
    | some slot => operations.write p slot v
    | none => Resolved.malformed "missing named status"

def Shape.run (s : Shape) (env : Layout.Activation Item) : List (Term Item) → Term Item
  | [] => Resolved.malformed "missing optional producer"
  | source::terms =>
    let clear := fun (_ : List Item) => skip
    match s.failure with
    | .slots ps =>
      match fill ps terms with
      | some xs => Optional.fallback status source .discard xs clear
      | none => Resolved.malformed "missing optional result"
    | .fallback _ => Optional.run status source values fun _ _ => Control.ordered terms
    | .panic spelling procName =>
      Optional.panicOnError status source s.atUse spelling procName (fun _ => "false")
    | .early prior last =>
      Optional.propagate status source s.atUse (prior.map (saved s.atUse env)) clear
        (publish s.atUse env last)
    | .leave toSite => Optional.run status source values fun _ _ => .finish (.leave s.atUse toSite)
    | .again toSite => Optional.run status source values fun _ _ => .finish (.again s.atUse toSite)

end Production.Standard.General.Source.Raw.Opt
