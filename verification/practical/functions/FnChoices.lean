import CallTargets

namespace Practical.CheckedFn.Choices
open Practical.Calls.Targets
set_option autoImplicit false

-- Runtime selection is defined from values and positions. Checking a
-- branch uses walk instead. An absent value never denotes a known nil.
variable {K : Type}
def choices (env : Env K) : Expr K → List (Option K)
  | .literal k => [k]
  | .slot n => env[n]?.toList
  | .choose a b => choices env a ++ choices env b
  | .bind x rest => (choices env x).flatMap fun v => choices (v::env) rest
  | .unknown => []

variable {env : Env K} {e : Expr K} {k : Option K}

theorem sound (hit : k ∈ choices env e) : Eval env e k := by
  induction e generalizing env k with
  | literal => simp [choices] at hit; subst k; exact .value
  | slot => exact .read (by simpa [choices] using hit)
  | choose a b ia ib =>
    rcases List.mem_append.mp hit with l|r
    · exact .left (ia l)
    · exact .right (ib r)
  | bind x rest ix ir =>
    obtain ⟨v,first,second⟩ := List.mem_flatMap.mp hit
    exact .save (ix first) (ir second)
  | unknown => contradiction

theorem complete (actual : Eval env e k) {check} (yes : walk env e check) :
    k ∈ choices env e := by
  induction actual generalizing check with
  | value => exact List.mem_cons_self
  | read hit => simp [choices,hit]
  | left _ ih => exact List.mem_append.mpr (.inl (ih (Bool.and_eq_true_iff.mp yes).1))
  | right _ ih => exact List.mem_append.mpr (.inr (ih (Bool.and_eq_true_iff.mp yes).2))
  | save first _ a b =>
    rw [walk] at yes
    exact List.mem_flatMap.mpr ⟨_,a yes,b (every first yes)⟩
  | any => contradiction

-- Branching consumes at most one alternative at a time. A duplicate
-- target remains a real alternative. An empty list cannot be invoked.
inductive Pick (K : Type) where
  | missing
  | select (v : Option K)
  | later (rest : List (Option K))

def pick (more : Bool) : List (Option K) → Pick K
  | [] => .missing
  | [a] => .select a
  | a::b::xs => if more then .later (b::xs) else .select a

inductive Select : List (Option K) → Option K → Prop where
  | now {xs b k} : pick b xs = .select k → Select xs k
  | next {xs b ys k} : pick b xs = .later ys → Select ys k → Select xs k

theorem accessible {xs : List (Option K)} : Select xs k ↔ k ∈ xs := by
  constructor
  · intro selected
    induction selected with
    | @now xs b v hit =>
      match xs with
      | [] => contradiction
      | [_] => cases hit; exact .head _
      | _::_::_ => cases b <;> cases hit; exact .head _
    | @next xs b ys v hit _ ih =>
      match xs with
      | [] => contradiction
      | [_] => contradiction
      | _::_::_ => cases b <;> cases hit; exact .tail _ ih
  · induction xs with
    | nil => simp
    | cons a xs ih =>
      intro mem
      rcases List.mem_cons.mp mem with rfl|more
      · exact .now (b := false) (by cases xs <;> rfl)
      · cases xs with
        | nil => contradiction
        | cons x ys => exact .next (b := true) rfl (ih more)

theorem exactTargets {check} (yes : walk env e check) :
    Select (choices env e) k ↔ Eval env e k :=
  accessible.trans ⟨sound,fun path => complete path yes⟩

end Practical.CheckedFn.Choices
