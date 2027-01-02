import HOrder

namespace Practical.Hardening.Mixed
open Practical.Hardening.Order
set_option autoImplicit false

-- Labels denote the lexical target, not the position of the helper.
inductive Target where
  | ret
  | br (label : Nat)
  | cont (label : Nat)
  deriving DecidableEq

structure Failure where
  target : Target
  site : Nat
  -- Only procedure return carries a user-visible failure value.
  error : Nat
  deriving DecidableEq

def sourceFailure (route : Nat → Target) (payload : Nat → Nat) (i : Nat) : Failure :=
  ⟨route i, i, if route i = .ret then payload i else 0⟩

-- Tags start at one. Zero is reserved for a successful result. The decoder
-- consumes the last status first and stops at the first failing status.
def tag (d : Target) : List Target → Nat
  | [] => 0
  | x :: xs => if x = d then 1 else tag d xs + 1

def peel : List Target → Nat → Option Target
  | [], _ => none
  | d :: ds, n =>
    match peel ds (n-1) with
    | some r => some r
    | none => if n = 1 then some d else none

theorem success (ds) : peel ds 0 = none := by
  induction ds <;> simp_all [peel]

theorem destination {d : Target} {ds : List Target} (h : d ∈ ds) :
    peel ds (tag d ds) = some d := by
  induction ds with
  | nil => simp at h
  | cons x xs ih =>
    by_cases eq : x = d
    · simp [tag,eq,peel,success]
    · have mem : d ∈ xs := (List.mem_cons.mp h).resolve_left (Ne.symm eq)
      simp [peel,tag,eq,ih mem]

structure Packet where
  dest : Nat
  origin : Nat
  status : Nat
  deriving DecidableEq

structure Plan where
  table : List Target
  route : Nat → Target
  payload : Nat → Nat

def pack (p : Plan) (i : Nat) : Packet :=
  ⟨tag (p.route i) p.table, i, if p.route i = .ret then p.payload i else 0⟩

def decode (ds : List Target) (a : Packet) : Option Failure :=
  (peel ds a.dest).map fun d => ⟨d,a.origin,a.status⟩

theorem roundTrip {p : Plan} {i : Nat} (h : p.route i ∈ p.table) :
    decode p.table (pack p i) = some (sourceFailure p.route p.payload i) := by
  simp [decode,pack,destination h,sourceFailure]

-- Unlike the source semantics, a nested call propagates a tagged failure.
-- No intermediate procedure interprets a label or changes an error or site.
inductive Reply where
  | normal (stack : List Nat) (s : State)
  | early (a : Packet) (s : State)
  | malformed
  deriving DecidableEq

def execute (p : Plan) : Code → List Nat → State → Reply
  | .done,xs,s => .normal xs s
  | .push x k,xs,s => execute p k (x::xs) s
  | .load k,xs,s => execute p k (s.cell::xs) s
  | .store n k,xs,s => execute p k xs {s with cell := n}
  | .mark i k,xs,s => execute p k xs (note s i)
  | .fail i,_,s => .early (pack p i) s
  | .combine r k,z::y::x::xs,s => execute p k (combine r x y z s.cell::xs) s
  | .branch a b,x::xs,s => if x = 0 then execute p b xs s else execute p a xs s
  | .call body k,xs,s =>
    match execute p body [] s with
    | .normal [v] t => execute p k (v::xs) t
    | .early a t => .early a t
    | _ => .malformed
  | _,_,_ => .malformed

def encode (p : Plan) : Result → Reply
  | .normal xs t => .normal xs t
  | .early i t => .early (pack p i) t
  | .malformed => .malformed

theorem simulation (p c xs s) : execute p c xs s = encode p (run c xs s) := by
  induction c generalizing xs s with
  | done | fail => rfl
  | push _ _ ih | load _ ih | store _ _ ih | mark _ _ ih => rw [execute,run,ih]
  | combine r k ih =>
    match xs with
    | [] | [_] | [_,_] => rfl
    | _::_::_::_ => rw [execute,run,ih]
  | branch a b ha hb =>
    cases xs with
    | nil => rfl
    | cons x xs => rw [execute,run]; split <;> simp_all only
  | call body k hb hk =>
    rw [execute,run,hb]
    cases run body [] s with
    | early | malformed => rfl
    | normal ys t =>
      match ys with
      | [] | _::_::_ => rfl
      | [v] => exact hk (v::xs) t

theorem normal {e s x t} (h : eval e s = .value x t) (p k xs) :
    execute p (lower e k) xs s = execute p k (x::xs) t := by
  rw [simulation,simulation,preserve,h,resume]

theorem bypass {e s i t} (h : eval e s = .exit i t) (p k xs) :
    execute p (lower e k) xs s = .early (pack p i) t := by
  rw [simulation,stop h,encode]

theorem nesting (depth e p k xs s) :
    execute p (lower (nest depth e) k) xs s = execute p (lower e k) xs s := by
  rw [simulation,simulation,Order.nesting]

-- The caller determines which frames are crossed. Each list is in
-- registration order, including defers of enclosing scopes when exited.
def unwind : List Nat → State → State
  | [],s => s
  | i::is,s => note (unwind is s) i

theorem lifo (is s) : (unwind is s).events = s.events ++ is.reverse := by
  induction is <;> simp_all [unwind,note]

theorem scopes (outer inner s) :
    unwind (outer ++ inner) s = unwind outer (unwind inner s) := by
  induction outer <;> simp_all [unwind]

def dispatch (ds : List Target) (crossed : Target → List Nat) :
    Reply → Option (Failure × State)
  | .early a s => (decode ds a).map fun f => (f,unwind (crossed f.target) s)
  | _ => none

theorem delivered {p : Plan} {e s i t} (h : eval e s = .exit i t)
    (covered : p.route i ∈ p.table) (crossed k xs) :
    dispatch p.table crossed (execute p (lower e k) xs s) =
      some (sourceFailure p.route p.payload i,unwind (crossed (p.route i)) t) := by
  rw [bypass h,dispatch,roundTrip covered]
  rfl

-- Static discovery includes both sides of a lazy choice, even if this
-- invocation cannot reach one of them. No site in a witness is required.
def sites : Expr → List Nat
  | .leave i => [i]
  | .helper e | .visit _ e | .write _ e => sites e
  | .strict _ a b c | .choose a b c => sites a ++ sites b ++ sites c
  | .lit _ | .read | .query _ _ => []

theorem reachable {e s i t} (h : eval e s = .exit i t) : i ∈ sites e := by
  induction e generalizing s with
  | lit | read | query => simp [eval] at h
  | leave j => simp [eval] at h; simp [sites,h]
  | visit _ _ ih | write _ _ ih | helper _ ih =>
    rw [eval] at h
    rw [sites]
    exact ih h
  | strict r a b c ha hb hc =>
    simp only [sites,List.mem_append]
    rw [eval] at h
    cases h₁ : eval a s with
    | exit =>
      rw [h₁,next] at h
      exact .inl (.inl (ha (h₁.trans h)))
    | value x s₁ =>
      rw [h₁,next] at h
      cases h₂ : eval b s₁ with
      | exit =>
        rw [h₂,next] at h
        exact .inl (.inr (hb (h₂.trans h)))
      | value y s₂ =>
        rw [h₂,next] at h
        cases h₃ : eval c s₂ with
        | value => simp [h₃,next] at h
        | exit =>
          rw [h₃,next] at h
          exact .inr (hc (h₃.trans h))
  | choose g a b hg ha hb =>
    simp only [sites,List.mem_append]
    rw [eval] at h
    cases h₁ : eval g s with
    | exit =>
      rw [h₁,next] at h
      exact .inl (.inl (hg (h₁.trans h)))
    | value v s₁ =>
      rw [h₁,next] at h
      split at h
      · exact .inr (hb h)
      · exact .inl (.inr (ha h))

def tableFor (ds : List Target) : List Target :=
  let unique := ds.eraseDups
  if .ret ∈ unique then .ret :: unique.erase .ret else unique

theorem exactTable (d ds) : d ∈ tableFor ds ↔ d ∈ ds := by
  unfold tableFor
  dsimp only
  split
  · by_cases h : d = Target.ret
    · subst d
      simp_all [List.mem_eraseDups]
    · simp [List.mem_erase_of_ne h,h,List.mem_eraseDups]
  · exact List.mem_eraseDups

def collect (e : Expr) (route : Nat → Target) (payload : Nat → Nat) : Plan :=
  ⟨tableFor ((sites e).map route),route,payload⟩

theorem fromExpression {e s i t} (h : eval e s = .exit i t) (route payload crossed k xs) :
    dispatch (collect e route payload).table crossed
        (execute (collect e route payload) (lower e k) xs s) =
      some (sourceFailure route payload i, unwind (crossed (route i)) t) := by
  apply delivered h
  exact (exactTable _ _).mpr (List.mem_map_of_mem (reachable h))

end Practical.Hardening.Mixed
