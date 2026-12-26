import P3GeneralRowRetry
import P3GeneralRowDeliveryCases

namespace Production.Standard.General.Resolved.Core.Transfer.Lists.Tests
open PartC Control Contracts.Rows Transfer.Tests
set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxRecDepth 50000
set_option maxHeartbeats 35000000

def blank : State := ⟨start.2,none,Space.vacant,[]⟩

theorem prepared : Incoming blank.heap blank.outer blank.rows start.1 ∧
    Allowed blank (some 53) := by
  refine ⟨⟨Flow.endableIff.mp (by decide +kernel),by decide +kernel,by decide +kernel,
    by simp [Space.apart,blank],by simp [blank]⟩,by decide +kernel,?_⟩
  intro _ key _
  refine ⟨by simp [Space.Accessible,blank],?_,?_⟩
  · simp [Fresh,blank,start,claim,Literal.initial]
  · simp [freeOfLoans,blank,start,claim,Literal.initial]

-- Non-vacuity. Any finite number of allocator refusals, then a store,
-- recovery through the real slot and a table ready for cleanup.
theorem success (n : Nat) :
    ∃ k outer, Sequence input start.1 blank
        (List.replicate n (.append input false) ++ [.append input true]) k ∧
      k.outer = some outer ∧
      Contracts.Rows.Table k.heap outer k.rows ∧
      let s := slotAt k.heap outer 0
      recover s k.heap (capture s.part.base start.1 8) = some (Flow.successor start.1 7) := by
  have valid : blank.valid := initial _
  obtain ⟨incoming,allow⟩ := prepared
  obtain ⟨k,run,ok⟩ := proceed valid incoming allow (.inr rfl)
  obtain ⟨good,present,_,⟨t,owner,rows⟩,_,_,_,_,free⟩ := ok
  obtain ⟨outer,found⟩ := Option.isSome_iff_exists.mp present
  have placed : Loaded k.heap (some outer) k.block k.rows := found ▸ good
  have ticket : t = 7 := Option.some.inj owner.symm
  subst t
  have item : k.rows[0]? = some (Flow.successor start.1 7) := by rw [rows]; rfl
  obtain ⟨new,held,claim⟩ := regain placed item
  have current : new = 8 := Option.some.inj held.symm
  subst new
  exact ⟨k,outer,retries valid rfl allow.1 (.next allow run (.nil k)) n,found,
    table placed (free (by simp [Space.Accessible,blank]) outer found),claim⟩

def result (s : State) (w : Window) (r : Option Nat) :=
  (attempt s w r).map fun (ok,k) => (ok,k.outer,k.rows,k.block.bits.length,
    k.block.references,Flow.endable k.heap w)

def grant : Window := ⟨⟨53,2,0⟩,128,true,some 0⟩

theorem observations :
    result blank start.1 none = some (false,none,[],0,[],true) ∧
    result blank start.1 (some 53) =
      some (true,some grant,[Flow.successor start.1 7],128,[(0,start.1.base)],false) ∧
    (attempt blank (Fixed.borrow start.1) (some 53)).isSome = false := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

-- The retired last position has non-nil bytes. Replacing that position
-- does not revoke any authority held by the owner of the popped row.
def reused := do
  let (_,s) ← attempt blank start.1 (some 53)
  let (v,h) := claim s.heap 71 2 (Pilot.encode 17)
  let popped := {s with heap := h, rows := []}
  let (ok,k) ← attempt popped v none
  return (ok,k.outer,k.block.references,Flow.endable k.heap (Flow.successor start.1 7),
    Flow.endable k.heap v,Flow.endable k.heap (Flow.successor v 2))

theorem nonzeroTail :
    reused = some (true,some grant,[(0,⟨71,3,0⟩)],true,false,true) := by decide +kernel

theorem noDuplication {h old xs w} (incoming : Incoming h old xs w) :
    w ∉ xs ∧ old ≠ some w ∧ ¬Incoming (retire h w.base) old xs w := by
  refine ⟨fun mem => incoming.separate w mem ⟨rfl,rfl⟩,
    fun eq => incoming.outside w eq ⟨rfl,rfl⟩,?_⟩
  intro again
  have live := Authority.ownerLive again.full
  simp only [retire,releasedViews] at live
  exact live.2 ⟨rfl,rfl⟩

end Production.Standard.General.Resolved.Core.Transfer.Lists.Tests
