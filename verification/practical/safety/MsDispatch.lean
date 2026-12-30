import MsStack

namespace Practical.Memory.Dispatch
open PartC Production Production.Standard Flow Vetting
open Production.Standard.General hiding origin
open History Safety Practical.Cleanup Program
set_option autoImplicit false

open Practical.Calls Targets
-- Register code. K is the full specialized key, never just its signature.
-- A missing lexical slot stops evaluation. A present nil needs the guard.
inductive Op (K : Type) where
  | store (x : Option K)
  | get (index : Nat)
  | either (left right : Op K)
  | push
  | pop
  | after (first next : Op K)
  | arbitrary

variable {K : Type}
def emit : Expr K → Op K
  | .literal v => .store v
  | .slot i => .get i
  | .choose a b => .either (emit a) (emit b)
  | .bind a b => .after (emit a) (.after .push (.after (emit b) .pop))
  | .unknown => .arbitrary

-- An arbitrary register value can represent an unknown target. It can
-- never be treated as permission to skip an active call.
abbrev Reg (K : Type) := Env K × Option K
def run : Op K → Reg K → Reg K → Prop
  | .store v,x,y => y = (x.1,v)
  | .get i,x,y => x.1[i]? = some y.2 ∧ y.1 = x.1
  | .either a b,x,y => run a x y ∨ run b x y
  | .push,x,y => y = (x.2::x.1,x.2)
  | .pop,x,y => ∃ v, x.1 = v::y.1 ∧ y.2 = x.2
  | .after a b,x,y => ∃ z, run a x z ∧ run b z y
  | .arbitrary,x,y => y.1 = x.1

theorem exactTargets (e : Expr K) (s : Env K) (initial : Option K) (out : Reg K) :
    run (emit e) (s,initial) out ↔ out.1 = s ∧ Eval s e out.2 := by
  obtain ⟨t,v⟩ := out
  induction e generalizing s t initial v with
  | literal k =>
    simp only [emit,run,Prod.mk.injEq]
    exact and_congr_right fun _ => ⟨fun eq => eq.symm ▸ .value,fun ev => by cases ev; rfl⟩
  | slot i =>
    simp only [emit,run]
    exact ⟨fun h => ⟨h.2,.read h.1⟩,fun ⟨ev,r⟩ => ⟨by cases r; assumption,ev⟩⟩
  | choose a b left right =>
    simp only [emit,run,left,right]
    constructor
    · rintro (⟨eq,r⟩|⟨eq,r⟩)
      · exact ⟨eq,.left r⟩
      · exact ⟨eq,.right r⟩
    · rintro ⟨eq,r⟩
      cases r with
      | left x => exact .inl ⟨eq,x⟩
      | right x => exact .inr ⟨eq,x⟩
  | bind a b first body =>
    simp only [emit,run]
    constructor
    · rintro ⟨⟨localEnv,w⟩,saved,_,rfl,⟨resultEnv,value⟩,called,u,stack,eq⟩
      obtain ⟨rfl,initialValue⟩ := (first _ _ _ _).mp saved
      obtain ⟨rfl,answer⟩ := (body _ _ _ _).mp called
      cases stack
      exact ⟨rfl,eq.symm ▸ .save initialValue answer⟩
    · rintro ⟨rfl,applied⟩
      cases applied with
      | @save _ _ _ w _ found called =>
        exact ⟨(t,w),(first _ _ _ _).mpr ⟨rfl,found⟩,_,rfl,
          (w::t,v),(body _ _ _ _).mpr ⟨rfl,called⟩,w,rfl,rfl⟩
  | unknown => exact ⟨fun eq => ⟨eq,.any⟩,fun p => p.1⟩

def selected (u : Practical.Calls.Graph.Use) (key : Option Callee) :=
  run (emit u.expr) (u.env,none) (u.env,key)

theorem matchesSource (u key) : selected u key ↔ Eval u.env u.expr key := by
  simp [selected,exactTargets]

theorem guarded {u : Practical.Calls.Graph.Use} {ok} (test : verify true u.guarded u.env u.expr ok)
    (key) (actual : selected u key) : key.elim u.guarded ok = true :=
  every ((matchesSource _ _).mp actual) (show walk u.env u.expr (fun v => v.elim u.guarded ok) from test)

end Practical.Memory.Dispatch
