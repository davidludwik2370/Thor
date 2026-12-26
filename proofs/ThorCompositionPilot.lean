import ThorComposition
import ThorTypedContexts

/- Core 8.2 instance. Resolve source operands using the declaration's old
   scope. Operands lower to independent target terms, never source syntax.
   Scalar calls use the typed core oracle. Ordered multi-result calls use
   a separate signature and an external, typed calling convention. -/
namespace ThorCompositionPilot
open ThorComposition ThorLocalTyping
open ThorLocalHistory (Inputs)
open ThorLocalEmission (Result)
open ThorFrontInfer (Ty)
open ThorIndexRoute (Span)
open ThorInput (Bytes)
open ThorTyped (Config Value TypeOf Interface Input)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def key (s : Site) : ThorTyped.Key := ⟨s.1.file,s.2,s.1.specialization⟩
def pos (s : Scope) (r : Span) : ThorTyped.Site := ⟨s.unit.file,r.1,r.2⟩
def word := atom "int"
def viewTy := Ty.wrap "[]" word

theorem bindingIdentity (x y) : key x = key y ↔ x = y := by
  rcases x with ⟨⟨_,_⟩,_⟩
  rcases y with ⟨⟨_,_⟩,_⟩
  simp [key,and_comm,and_left_comm]

def callee (s : Scope) (id : Id) : Option (ThorTyped.Key × List Ty) := do
  let (site,.function [arg] ret) ← resolve s id.1 | none
  guard (arg == word)
  return (key site,ret)

theorem found {s : Scope} {id : Id} {site ret}
    (near : Nearest id.1 (visible s) (site,.function [word] ret)) :
    callee s id = some (key site,ret) := by
  simp [callee,guard,resolve,nearest.mpr near]

def read (raw : Bytes) (s : Scope) : Expr → Option ThorTyped.Source.Expr
  | .ref id => do
    let (site,.values [t]) ← resolve s id.1 | none
    guard (t == word || t == viewTy)
    return .use (key site)
  | .form (.op "Literal" "integer" p) [] => do
    let .natural n ← literal raw "integer" p | none
    return .integer n
  | .form (.op "Paren" _ _) [a] => read raw s a
  | .form (.op "Unary" "-" _) [a] => do return .neg (← read raw s a)
  | .form (.op "Index" _ r) [a,b] => do
    return .index (pos s r) false (← read raw s a) (← read raw s b)
  | .form (.op "Call" _ r) [.ref id,a] => do
    let (k,ts) ← callee s id
    guard (ts == [word])
    return .call (pos s r) k (← read raw s a)
  | _ => none

-- Relate concrete occurrences to *both* type systems. An int literal
-- is untyped in local inference until the surrounding operator uses it.
inductive Spells (raw : Bytes) (s : Scope) (c : Config) (h : Interface) :
    Expr → Meaning → ThorTyped.Source.Expr → TypeOf → Prop where
  | num {id : Id} : Nearest id.1 (visible s) (site,.values [word]) →
      h.lookup (key site) = some .int →
      Spells raw s c h (.ref id) (.values [word]) (.use (key site)) .int
  | items {id : Id} : Nearest id.1 (visible s) (site,.values [viewTy]) →
      h.lookup (key site) = some (.view writable) →
      Spells raw s c h (.ref id) (.values [viewTy]) (.use (key site)) (.view writable)
  | natural : literal raw "integer" r = some (.natural n) → c.fits n = true →
      Spells raw s c h (.form (.op "Literal" "integer" r) []) (.natural n) (.integer n) .int
  | paren : Spells raw s c h a m x t →
      Spells raw s c h (.form (.op "Paren" op r) [a]) m x t
  | neg : Spells raw s c h a m x .int →
      rules raw (.op "Unary" "-" r) [m] = some m' →
      Spells raw s c h (.form (.op "Unary" "-" r) [a]) m' (.neg x) .int
  | index : Spells raw s c h a ma x (.view writable) → Spells raw s c h b mb y .int →
      indexType ma mb = some (.values [word]) → (pos s r).ok = true →
      h.effects.reads = true →
      Spells raw s c h (.form (.op "Index" op r) [a,b]) (.values [word])
        (.index (pos s r) false x y) .int
  | call {id : Id} : Nearest id.1 (visible s) (site,.function [word] [word]) →
      Spells raw s c h a m x .int →
      invoke (.function [word] [word]) [m] = some (.values [word]) →
      (pos s r).ok = true → h.effects.calls = true → h.imports.contains (key site) = true →
      Spells raw s c h (.form (.op "Call" op r) [.ref id,a]) (.values [word])
        (.call (pos s r) (key site) x) .int

variable {raw : Bytes} {s : Scope} {c : Config} {h : Interface} {a : Expr} {m : Meaning} {x : ThorTyped.Source.Expr} {t : TypeOf}

theorem reads (sp : Spells raw s c h a m x t) : read raw s a = some x := by
  induction sp with
  | num n _ | items n _ => simp [read,guard,resolve,nearest.mpr n]
  | call n _ _ _ _ _ ih => simp [read,guard,found n,ih]
  | natural eq _ => simp [read,eq]
  | paren _ ih | neg _ _ ih => simp [read,ih]
  | index _ _ _ _ _ l r => simp [read,l,r]

theorem derives (sp : Spells raw s c h a m x t) :
    ∃ us, Typed (rules raw) s a ⟨m,us⟩ := by
  induction sp with
  | num n _ | items n _ => exact ⟨_,.name n⟩
  | natural eq _ => exact ⟨_,.app .nil eq⟩
  | paren _ ih =>
    obtain ⟨_,p⟩ := ih
    exact ⟨_,.app (.cons p .nil) rfl⟩
  | neg _ eq ih =>
    obtain ⟨_,p⟩ := ih
    exact ⟨_,.app (.cons p .nil) eq⟩
  | index _ _ eq _ _ l r =>
    obtain ⟨_,p⟩ := l
    obtain ⟨_,q⟩ := r
    exact ⟨_,.app (.cons p (.cons q .nil)) eq⟩
  | call n _ eq _ _ _ ih =>
    obtain ⟨_,p⟩ := ih
    exact ⟨_,.app (.cons (.name n) (.cons p .nil)) eq⟩

theorem typed (sp : Spells raw s c h a m x t) : ThorTyped.Source.infer c h x = some t := by
  induction sp with
  | num _ eq | items _ eq => exact eq
  | paren _ ih => exact ih
  | natural _ fits => simp [ThorTyped.Source.infer,fits]
  | neg _ _ ih => simp [ThorTyped.Source.infer,ih]
  | index _ _ _ ok rd l r => simp [ThorTyped.Source.infer,l,r,ok,rd,guard]
  | call _ _ _ ok calls imp ih => simpa [ThorTyped.Source.infer,ok,calls,ih] using imp

-- Finite prefixes, stop locations, return values and infinite tails are
-- retained verbatim. A cleanup token denotes a dynamic int array here.
structure World where
  state : ThorTyped.State := {}
  exit : Option ThorTyped.Result := none

inductive Datum where
  | number (n : Int)
  | flag (b : Bool)
  | owner (token : Nat)
  deriving DecidableEq, Repr

def dyn := Ty.wrap "[dynamic]" word

def domain (h : Interface) : Domain World Datum where
  has v t := match v with
    | .number _ => t = word
    | .flag _ => t = boolean
    | .owner _ => t = dyn
  leaves k w := match w.exit with
    | some (.stopped _ fault) => k = 1 ∧ fault ≠ .malformed
    | some (.returned v) => k = 2 ∧ v.ty = h.result
    | _ => False
  diverges w := ∃ tail, w.exit = some (.diverges tail)

abbrev Outcome := Result World Datum
abbrev Next := Int → World → Outcome
def finish (r : ThorTyped.Observation) (next : Next) : Outcome :=
  let u : World := ⟨r.state,some r.result⟩
  match r.result with
  | .normal (.num n) => next n ⟨r.state,none⟩
  | .normal _ => .leave 0 u
  | .stopped .. => .leave 1 u
  | .returned _ => .leave 2 u
  | .diverges _ => .diverge u

theorem finishTyped {r : ThorTyped.Observation} {ts} {next : Next}
    (ok : ThorTyped.Results.conforms h.result .int r.result)
    (produce : ∀ n w, Matches (domain h) ts (next n w)) :
    Matches (domain h) ts (finish r next) := by
  rcases r with ⟨res,state⟩
  cases res with
  | normal v =>
    cases v <;> simp only [ThorTyped.Results.conforms,Value.ty] at ok <;>
      first | contradiction | exact produce _ _
  | stopped => exact ⟨rfl,ok⟩
  | returned => exact ⟨rfl,ok⟩
  | diverges => exact ⟨_,rfl⟩

abbrev Emitter := ThorTyped.Source.Expr → ThorTyped.Odin.Term
abbrev Bridge := ThorTyped.Contexts.Linked

def one : Next := fun n w => .ok w [.number n]

def scalar (raw : Bytes) (s : Scope) (c : Config) (h : Interface) (input : Input)
    (emit : Emitter) : Family World Datum ThorTyped.Odin.Term where
  source e w := match read raw s e with
    | some y => finish (ThorTyped.Source.eval c input y w.state) one
    | none => .leave 0 w
  emit e := (read raw s e).map emit
  inspect code := if ThorTyped.Odin.infer c h code == some .int then some [word] else none
  execute code w := finish (ThorTyped.Odin.eval c input code w.state) one

variable {i : Inputs} {input : Input} {emit : Emitter} {flag : Bool}

theorem scalarReady (ops : i.ops = rules raw)
    (allowed : ThorTyped.accepts c h input = true) (lower : Bridge c emit)
    (sp : Spells raw i.scope c h a (.values [word]) x .int)
    (origin : ∃ fs, ThorLocalAccess.sources i.layout i.scope i.store i.other a = some fs) :
    Ready (domain h) i flag (scalar raw i.scope c h input emit) a := by
  obtain ⟨uses,localTy⟩ := derives sp
  obtain ⟨flows,access⟩ := origin
  refine ⟨emit x,⟨.values [word],uses⟩,[word],flows,ops.symm ▸ localTy,rfl,access,
    by simp [scalar,reads sp],by simp [scalar,lower.types,typed sp],?_,?_⟩
  · intro w
    simp only [scalar,reads sp]
    apply finishTyped (ThorTyped.Results.source allowed x (typed sp) w.state)
    exact fun _ _ => TypedPack.cons rfl .nil
  · intro w
    simp only [scalar,reads sp,lower.actions]

-- Ordered external results. No postulated relation between source and
-- target runs. Both sides call the same ABI after evaluating their own
-- argument. Failure and nontermination bypass the external call.
structure Calls where
  signatureOf : ThorTyped.Key → Option (List Ty)
  apply : ThorTyped.Site → ThorTyped.Key → Next

def Total (h : Interface) (calls : Calls) :=
  ∀ k ts, calls.signatureOf k = some ts →
    ∀ p n w, Matches (domain h) ts (calls.apply p k n w)

structure Apply (E : Type) where
  path : ThorTyped.Site
  calleeKey : ThorTyped.Key
  argument : E

def group (raw : Bytes) (s : Scope) : Expr → Option (Apply ThorTyped.Source.Expr)
  | .form (.op "Call" _ r) [.ref id,arg] => do
    let (k,_) ← callee s id
    return ⟨pos s r,k,← read raw s arg⟩
  | _ => none

def packed (raw : Bytes) (s : Scope) (c : Config) (h : Interface) (input : Input)
    (calls : Calls) (emit : Emitter) : Family World Datum (Apply ThorTyped.Odin.Term) where
  source e w := match group raw s e with
    | none => .leave 0 w
    | some f => finish (ThorTyped.Source.eval c input f.argument w.state)
        (calls.apply f.path f.calleeKey)
  emit e := (group raw s e).map fun f => ⟨f.path,f.calleeKey,emit f.argument⟩
  inspect code := do
    guard (ThorTyped.Odin.infer c h code.argument == some .int)
    calls.signatureOf code.calleeKey
  execute code w := finish (ThorTyped.Odin.eval c input code.argument w.state)
    (calls.apply code.path code.calleeKey)

def externalCall (s : Scope) : Expr → Bool
  | .form (.op "Call" _ _) [.ref id,_] => (callee s id).any (fun f => f.2 != [word])
  | _ => false

def family (raw : Bytes) (s : Scope) (c : Config) (h : Interface) (input : Input)
    (calls : Calls) (emit : Emitter) :=
  union (externalCall s) (packed raw s c h input calls emit) (scalar raw s c h input emit)

-- Only source conditions. Signature and parameter types are checked
-- independently of the generated argument, inspection and execution.
inductive Supports (raw : Bytes) (s : Scope) (c : Config) (h : Interface)
    (calls : Calls) : Expr → Prop where
  | plain {a : Expr} {x : ThorTyped.Source.Expr} : Spells raw s c h a (.values [word]) x .int → Supports raw s c h calls a
  | external {id : Id} {t : Ty} {site : Site} {ts : List Ty} {a : Expr} {m : Meaning} {x : ThorTyped.Source.Expr} {r : Span} {op : String} : Nearest id.1 (visible s) (site,.function [word] (t::ts)) →
      t::ts ≠ [word] → calls.signatureOf (key site) = some (t::ts) →
      Spells raw s c h a m x .int →
      invoke (.function [word] (t::ts)) [m] = some (.values (t::ts)) →
      (pos s r).ok = true →
      Supports raw s c h calls (.form (.op "Call" op r) [.ref id,a])

theorem internal (sp : Spells raw s c h a m x t) : externalCall s a = false := by
  cases sp with
  | call n _ _ _ _ _ => simp [externalCall,found n]
  | _ => rfl

variable {calls : Calls}

theorem ready (ops : i.ops = rules raw) (allowed : ThorTyped.accepts c h input = true)
    (abi : Total h calls) (lower : Bridge c emit)
    (sp : Supports raw i.scope c h calls a)
    (origin : ∃ fs, ThorLocalAccess.sources i.layout i.scope i.store i.other a = some fs) :
    Ready (domain h) i flag (family raw i.scope c h input calls emit) a := by
  unfold family
  rw [dispatch]
  cases sp with
  | plain p =>
    rw [internal p]
    exact scalarReady ops allowed lower p origin
  | @external id typ site ts arg meaning term r op near different sig p eq _ =>
    have foundKey := found (id := id) near
    rw [ite_eq_left (by simp only [externalCall,foundKey,Option.any_some,bne_iff_ne]; exact different)]
    obtain ⟨uses,localTy⟩ := derives p
    obtain ⟨flows,access⟩ := origin
    have app : ∃ us, Typed (rules raw) i.scope
        (.form (.op "Call" op r) [.ref id,arg]) ⟨.values (typ::ts),us⟩ :=
      ⟨_,.app (.cons (.name near) (.cons localTy .nil)) eq⟩
    obtain ⟨us,der⟩ := app
    refine ⟨⟨pos i.scope r,key site,emit term⟩,⟨.values (typ::ts),us⟩,typ::ts,flows,
      ops.symm ▸ der,rfl,access,by simp [packed,group,foundKey,reads p],
      by simp [packed,lower.types,typed p,guard,sig],?_,?_⟩
    · intro w
      simp [packed,group,foundKey,reads p]
      exact finishTyped (ThorTyped.Results.source allowed term (typed p) w.state)
        (abi _ _ sig _)
    · intro w
      simp [packed,group,foundKey,reads p,lower.actions]

open ThorLocalSource
open ThorFrontGrammar (Stop)
open ThorLocalNative (markers)
open ThorLocalAccess (Admitted)
open ThorLocalEmission (Preservation)
open ThorLocalHistory (History)

-- Universal across contexts. No premise about the emitted declaration,
-- operand arity, target typing, equality of executions, or cache contents.
theorem pilot {child w k start before ts tok tail it sep o batch}
    (inputAt : child w k = i) (on : ThorLocalHistory.enabled w i = true)
    (atDecl : k.skip = before.length)
    (src : Source w.source start (before ++ (ts ++ tok::tail)))
    (dec : Declaration {} ts it sep) (stop : Stop tok)
    (ad : Admitted i.ops i.accepts i.layout i.scope i.store i.other (parts it.tree)
      (ThorLocalAccess.frozen it) o batch) (past : History)
    (ops : i.ops = rules w.source) (allowed : ThorTyped.accepts c h input = true)
    (abi : Total h calls) (lower : Bridge c emit)
    (all : ∀ e ∈ (parts it.tree).initializers, Supports w.source i.scope c h calls e) :
    ∃ p dst cs, ThorLocalHistory.after child past w k = .active (some p) ∧
      p.item = it ∧ p.obs = o ∧ p.batch = batch ∧
      build (family w.source i.scope c h input calls emit) (ThorLocalHistory.after child past w k) =
        some ⟨p.output,o,batch,cs⟩ ∧
      Preservation w.source ts it p.output dst ((markers ts).map Prod.fst) i.ops i.accepts i.scope o ∧
      Admitted i.ops i.accepts i.layout i.scope i.store i.other (parts dst.tree)
        (ThorLocalAccess.frozen it) o batch ∧
      Composed (domain h) i (family w.source i.scope c h input calls emit)
        it o p.output ((markers ts).map Prod.fst) cs := by
  obtain ⟨p,dst,cs,got,item,obs,store,pr,stat,ok⟩ :=
    history inputAt on atDecl src dec stop ad past fun e mem =>
      ready ops allowed abi lower (all e mem) (availableFlows ad mem)
  exact ⟨p,dst,cs,got,item,obs,store,delivered got item obs store ok,pr,stat,ok⟩

-- Any certified local replacement, on either side at arbitrary depths,
-- can be supplied to pilot, including the unchanged canonical lowering.
theorem replacement {before after} (left : ∀ pos, ThorTyped.Contexts.SourceLaw c (before pos))
    (right : ∀ pos, ThorTyped.Contexts.TargetLaw c (after pos)) :
    Bridge c (fun x => ThorTyped.Contexts.odin after []
      (ThorTyped.lower c (ThorTyped.Contexts.thor before [] x))) :=
  ThorTyped.Contexts.replace left (ThorTyped.Contexts.canonical c) right

end ThorCompositionPilot
