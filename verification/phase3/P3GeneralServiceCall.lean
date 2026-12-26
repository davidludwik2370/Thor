import P3GeneralWiring
import P3GeneralFoldOrigin
import P3GeneralService

namespace Production.Standard.General.Services.Library
open PartC Control Source Source.Sequence.Fold.Origin
set_option autoImplicit false
variable {α op : Type}

-- At an ordinary call after binding actuals, a retained source body
-- takes precedence over any value-level library summary. Only native
-- declarations without a source form may use the primitive catalogue.
-- Non-call syntax such as a type query keeps its own evaluation rule.
def target (forms : Callee → Option Wiring.Form) (v : Vocabulary op)
    (n : Native) (k : Callee) : Option (Callee ⊕ op) :=
  if (forms k).isSome then
    match n with
    | .installed .. => some (.inl k)
    | .builtin _ => none
  else (v.primitive n k).map Sum.inr

def selects (forms : Callee → Option Wiring.Form) (v : Vocabulary op)
    (name : NameAt) (k : Callee) (dest : Callee ⊕ op) :=
  ∃ b n, Denotes v.environment name b ∧ classify v.environment b = some n ∧
    member k n ∧ target forms v n k = some dest

def call (prim : Site → op → List α → Term α) (site : Site) (args : List (Term α)) :
    Callee ⊕ op → Term α
  | .inl k => invokeAt k site args
  | .inr f => .bind (Control.ordered args) (prim site f)

variable {forms : Callee → Option Wiring.Form} {v : Vocabulary op} {name k dest}

theorem direct {form} (picked : selects forms v name k dest) (source : forms k = some form) :
    dest = .inl k := by
  obtain ⟨_,n,_,_,_,eq⟩ := picked
  cases n <;> simp [target,source] at eq
  exact eq.symm

theorem intrinsic {f} (picked : selects forms v name k (.inr f)) :
    forms k = none ∧ Meaning v (.named name k) f := by
  obtain ⟨b,n,resolved,known,instanceOf,eq⟩ := picked
  cases h : forms k with
  | none =>
    simp [target,h] at eq
    exact ⟨rfl,b,n,resolved,known,instanceOf,eq⟩
  | some form => cases n <;> simp [target,h] at eq

-- No shortcut for a body that seems to give the right return value.
-- All arguments and callback effects run on the same machine as the caller.
theorem ordinary {defs : Package.Declarations α} {rules d} (linked : Wiring.Bodies defs rules forms)
    (picked : selects forms v name k dest) (body : defs k = some d)
    (prim : Site → op → List α → Term α) (site args) :
    call prim site args dest = invokeAt k site args ∧
    Package.byRule (Wiring.covered linked) k = some
      (Linking.Definition.activate ⟨d.head,fun p xs i => evaluate (d.source p xs i)⟩) := by
  have present := linked.retained k
  rw [body] at present
  obtain ⟨form,h⟩ := Option.isSome_iff_exists.mp present.symm
  rw [direct picked h,Package.sameTable]
  exact ⟨rfl,by simp [Package.canonical,body]⟩

-- core:slice.sort_by in the selected Odin. Each smoothsort comparison
-- takes two shallow values. Compare the opposite direction only on a
-- miss, with the same values and with the first call's effects retained.
def ordering (less : α → α → Term α) (yes : List α → Bool) (x y : α)
    (lt gt eq : Term α) : Term α :=
  branch yes (less x y) lt (branch yes (less y x) gt eq)

theorem reverse {p : Project α} {less : α → α → Term α} {yes x y lt gt eq h n xs vs k' j ys ws t l zs r u i}
    (first : Runs p (less x y) h n xs (.normal vs) k' j) (miss : yes vs = false)
    (second : Runs p (less y x) k' j ys (.normal ws) t l)
    (result : Runs p (if yes ws then gt else eq) t l zs r u i) :
    Runs p (ordering less yes x y lt gt eq) h n (xs ++ (ys ++ zs)) r u i := by
  apply Control.selected first
  simp only [miss,Bool.false_eq_true,ite_false]
  exact Control.selected second result

end Production.Standard.General.Services.Library
