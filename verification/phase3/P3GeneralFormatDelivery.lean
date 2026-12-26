import P3GeneralFormat
import P3GeneralLifetime

namespace Production.Standard.General.Formatting.Delivery
open PartC Control Lifetime
open ThorInput (Bytes)
set_option autoImplicit false

variable {α : Type} {p : Project α}

-- At native formatter dispatch supply the current registered procedure
-- (if any) for the actual type and verb. A decline takes the bad-verb
-- branch with the provider's effects intact. Never rerun the value.
def provider (chosen : Option (Term α)) (answer : List α → Bool)
    (ordinary accepted declined : Term α) : Term α :=
  match chosen with
  | none => ordinary
  | some op => .bind op (fun vs => if answer vs then accepted else declined)

theorem refused {op answer ordinary accepted declined h n xs vs k j ys result t l}
    (called : Runs p op h n xs (.normal vs) k j)
    (no : answer vs = false)
    (bad : Runs p declined k j ys result t l) :
    Runs p (provider (some op) answer ordinary accepted declined) h n
      (xs ++ ys) result t l := by
  unfold provider
  apply bind called
  simpa [no] using bad

-- Use the native writer's actual byte count. A count of zero makes
-- no memory access. The continuation handles short writes and errors
-- according to the chosen API, after any bytes actually accepted.
def write (atField : Site) (toPath : AccessPath) (offset : Nat) (data : Bytes)
    (sent : Nat) (resume : Window → Bool → Term α) : Option (Term α) := do
  guard (sent ≤ data.length && data.all (· < 256))
  let bytes := data.take sent
  let view ← into toPath.allocation offset bytes
  let after := resume view (sent == data.length)
  if sent == 0 then return after
  return .located toPath (.store atField toPath.allocation offset ⟨"[]u8",bytes,[]⟩ after)

-- A successful allocating helper returns the exact block, including
-- its release ticket. Empty output can use the empty string instead.
def owned (h : Heap) (data : Bytes) : Option Window → Prop
  | none => data = []
  | some w => w.owns h.shared ∧ ∃ v, h.shared.objects.lookup w.base = some v ∧
      v.bits = data ∧ v.references = [] ∧ Scope.bytes data

theorem extent {h data w} (ok : owned h data (some w)) :
    w.size = data.length ∧ w.owns h.shared := by
  obtain ⟨valid,v,found,same,_⟩ := ok
  obtain ⟨u,other,size⟩ := valid.2.2.2
  cases Option.some.inj (other.symm.trans found)
  exact ⟨by simp_all,valid⟩

theorem separate {w off bs view} (written : into w off bs = some view) (h data) :
    ¬owned h data (some view) :=
  fun ok => (borrowed written h).2 (extent ok).2

-- Evaluate caller operands first. The allocator is a procedure value
-- and its environment. Supply the current allocator only when omitted.
-- The result-copy continuation may itself fail, diverge or call back.
def materialize (current : Value) (explicit : Option Value)
    (render : Value → Term α) (copy : Value → List α → Term α)
    (destroy : Value → Term α) : Term α :=
  let allocator := explicit.getD current
  .ensure (.bind (render allocator) (copy allocator)) (fun _ => destroy allocator)

theorem delivered {current explicit chosen render copy destroy h n xs vs k i ys result t j zs u m}
    (selected : Option.getD explicit current = chosen)
    (run : Runs p (render chosen) h n xs (.normal vs) k i)
    (copied : Runs p (copy chosen vs) k i ys result t j)
    (clean : Runs p (destroy chosen) t j zs (.normal []) u m) :
    Runs p (materialize current explicit render copy destroy) h n
      ((xs ++ ys) ++ zs) result u m := by
  subst chosen
  exact unwind (bind run copied) clean

-- The exact result is still live after scratch destruction. Even a
-- full-length borrowing view may not be substituted for the final copy.
def published (before after : Heap) (data : Bytes) (block : Option Window) :=
  owned after data block ∧ ∀ w, block = some w → before.next ≤ w.base.generation

theorem fresh {before after data w} (ok : published before after data (some w))
    (initial : Fresh before) :
    w.size = data.length ∧ ¬live before.shared w.base := by
  refine ⟨(extent ok.1).1,?_⟩
  obtain bound := ok.2 w rfl
  rintro ⟨x,m,_,g⟩
  have earlier := initial x m
  omega

end Production.Standard.General.Formatting.Delivery
