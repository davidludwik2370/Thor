import ThorStorage

/- Declaration identities are resolved before lowering. Normalize aliases
   before selecting the unique exact candidate. A type query never evaluates
   its witness. Permissions are static admission conditions, erased in Odin. -/
namespace ThorResolve
open ThorSemantics

inductive TypeRef where
  | base (id : Nat)
  | alias (name : Nat) (ref : TypeRef)
  | param
  deriving DecidableEq

def instantiate (actual : Nat) : TypeRef → Nat
  | .base n => n
  | .param => actual
  | .alias _ t => instantiate actual t

def erase : TypeRef → TypeRef
  | .alias _ t => erase t
  | t => t

theorem normalize (a : Nat) (t : TypeRef) :
    instantiate a (erase t) = instantiate a t := by
  induction t <;> simp_all [erase,instantiate]

structure Candidate where
  id : Nat
  arg : TypeRef
  result : TypeRef
  pure : Bool
  deriving DecidableEq

def matchesArg (a : Nat) (pure : Bool) (c : Candidate) :=
  (instantiate a c.arg == a) && (!pure || c.pure)

def resolve (a : Nat) (pure : Bool) (cs : List Candidate) :=
  match cs.filter (matchesArg a pure) with
  | [c] => some (c.id,instantiate a c.result)
  | _ => none

theorem unique (a : Nat) (p : Bool) (cs : List Candidate) (id result : Nat)
    (ok : resolve a p cs = some (id,result)) :
    ∃ c, cs.filter (matchesArg a p) = [c] ∧ c.id = id ∧
      instantiate a c.arg = a ∧ instantiate a c.result = result ∧ (p → c.pure) := by
  unfold resolve at ok
  split at ok
  · rename_i c eq
    have mem : c ∈ cs.filter (matchesArg a p) := by simp [eq]
    have m := (List.mem_filter.mp mem).2
    simp [matchesArg] at m
    simp at ok
    exact ⟨c,eq,ok.1,m.1,ok.2,fun hp => m.2.resolve_left (by simp [hp])⟩
  · contradiction

-- Extending the namespace with a fresh helper cannot redirect user lookups.
theorem fresh (env : List (Nat × Nat)) (helper value x : Nat) (h : x ≠ helper) :
    ((helper,value)::env).lookup x = env.lookup x := by
  simp [List.lookup,show (x == helper) = false by simp [h]]

-- A write must pass both the declaration and the caller restriction.
def allows (writer mutableArg write : Bool) := (!writer || mutableArg) && (!write || writer)

theorem writable (w m : Bool) (ok : allows w m true) : w ∧ m := by
  cases w <;> cases m <;> simp_all [allows]

inductive Source where
  | app (site : Nat) (ty : TypeRef) (pure : Bool) (cs : List Candidate)
  | supply (site fallback : Nat) (explicit : Option Nat)
  | dependent (formal expr : Nat)
  | callback (site fnId : Nat)
  | access (site : Nat) (writer : Bool)
  | immutable (site : Nat) (literal : Bool)
  | imported (site : Nat) (member : Nat)

inductive Target where
  | specialized (site fnId actual result : Nat)
  | supplied (site selected : Nat)
  | explicitType (expr formal : Nat)
  | guarded (fnId site : Nat)
  | slice (site : Nat)
  | local (site : Nat) (readonlyStorage : Bool)
  | qualified (packageId member : Nat)
  deriving DecidableEq

-- Resolution failure has no translation certificate.
def lower : Source → Option Target
  | .app x ty p cs => do
      let a := instantiate 0 (erase ty)
      let (id,t) ← resolve a p cs
      return .specialized x id a t
  | .supply x d arg => some (.supplied x (arg.getD d))
  | .dependent x q => some (.explicitType q x)
  | .callback x f => some (.guarded f x)
  | .access x _ => some (.slice x)
  | .immutable x r => some (.local x r)
  | .imported x m => some (.qualified x m)

structure Env where
  value : Nat → Action Scalar
  call : Nat → Nat → Nat → Scalar → Cmd
  defaults : Nat → Option Nat
  instantiateBody : Nat → Nat → Cmd
  callback : Nat → Option (Scalar → Cmd)
  access : Nat → Cmd
  writable : Nat → Bool
  writes : Nat → Bool
  localValue : Nat → Bool → Cmd
  member : Nat → Nat → Cmd

def admitted (e : Env) : Source → Bool
  | .access x w => allows w (e.writable x) (e.writes x)
  | .immutable x _ => !e.writes x
  | _ => true

def source (e : Env) (s : Source) : Cmd :=
  if admitted e s then
    match s with
    | .app x ty p cs =>
      let a := instantiate 0 ty
      match resolve a p cs with
      | none => stop .rejected
      | some (id,t) => ThorSemantics.bind (e.value x) (e.call id a t)
    | .supply x d arg => match arg with
      | some id => e.member x id
      | none => e.member x d
    | .dependent x q => match e.defaults q with
      | none => stop .rejected
      | some ty => e.instantiateBody x ty
    | .callback x f => match e.callback f with
      | none => stop .trap
      | some cb => ThorSemantics.bind (e.value x) cb
    | .access x _ => e.access x
    | .immutable x r => e.localValue x r
    | .imported x m => e.member x m
  else stop .rejected

def target (e : Env) : Target → Cmd
  | .specialized x id a t => fun s => match e.value x s with
    | (.ok v,u) => e.call id a t v u
    | (.error r,u) => (.error r,u)
  | .supplied x id => e.member x id
  | .explicitType q x => ((e.defaults q).map (e.instantiateBody x)).getD (stop .rejected)
  | .guarded f x =>
    match e.callback f with
    | none => stop .trap
    | some cb => fun s => match e.value x s with
      | (.ok arg,t) => cb arg t
      | (.error r,t) => (.error r,t)
  | .slice x => e.access x
  | .local x r => e.localValue x r
  | .qualified x m => e.member x m

def Sound (s : Source) (t : Target) := ∀ e, admitted e s → target e t = source e s

theorem dispatch_arg (e : Env) (f x : Nat) (cb : Scalar → Cmd) (s t : World) (v : Scalar)
    (known : e.callback f = some cb) (once : e.value x s = (.ok v,t)) :
    target e (.guarded f x) s = cb v t := by simp [target,known,once]

theorem nil_guard (e : Env) (f x : Nat) (s : World) (nil : e.callback f = none) :
    target e (.guarded f x) s = (.error .trap,s) := by simp [target,nil,stop]

theorem replay (s : Source) (t : Target) (h : lower s = some t) : Sound s t := by
  intro e ok
  simp only [source,ok,ite_true]
  cases s with
  | app x ty p cs =>
    simp only [lower,normalize] at h
    cases r : resolve (instantiate 0 ty) p cs with
    | none => simp [r] at h
    | some pair =>
      obtain ⟨id,ty'⟩ := pair
      simp [r] at h
      subst t
      funext state
      simp [target,ThorSemantics.bind,r]
      cases e.value x state with
      | mk v u => cases v <;> rfl
  | supply x d arg =>
    simp [lower] at h
    subst t
    cases arg <;> rfl
  | dependent x q =>
    simp [lower] at h
    subst t
    cases r : e.defaults q <;> simp [target,r]
  | callback x f =>
    simp [lower] at h
    subst t
    cases r : e.callback f <;> simp [target,r]
    funext s
    simp only [ThorSemantics.bind]
    cases e.value x s with | mk v u => cases v <;> rfl
  | _ => simp [lower] at h; subst t; rfl

end ThorResolve
