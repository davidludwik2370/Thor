import P3GeneralRowOwners
import P3GeneralLifetime

/- Moving a row into a slot does not copy its elements. The stored
   slice still has two words. Keep caller-side transfer authority in
   the logical state, apart from those words. Rereading a relocation
   must never fetch the newest ticket on behalf of an older alias. -/
namespace Production.Standard.General.Resolved.Core.Transfer
open PartC Control Contracts.Containers
set_option autoImplicit false

structure Receipt where
  atSlot : Ref
  target : Ref
  bytes : Nat
  ticket : Nat
  deriving DecidableEq

-- A slot holding a copy of the same bytes must not inherit the receipt.
def capture (dst : Ref) (w : Window) (ticket : Nat) : Receipt :=
  ⟨dst,w.base,w.size,ticket⟩

def Receipt.owner (q : Receipt) : Window :=
  ⟨q.target,q.bytes,true,some q.ticket⟩

def view (q : Receipt) : Window := {q.owner with owner := none}

-- A transferred owner always has a relocation. Even at zero length,
-- nil bytes alone must not resurrect a prior receipt.
def image (q : Receipt) : Option Value := do
  let raw ← Nested.encode 0 (view q)
  return {raw with references := [(0,q.target)]}

def claimAt (h : Heap) (dst : Ref) (raw : Value) (q : Receipt) : Option Window := do
  guard (q.atSlot == dst && raw.references == [(0,q.target)])
  let w ← Nested.decode 0 true raw
  guard (w == view q && Flow.endable h q.owner)
  return q.owner

theorem exactClaim {h dst raw q w} :
    claimAt h dst raw q = some w ↔
      q.atSlot = dst ∧ raw.references = [(0,q.target)] ∧ Nested.decode 0 true raw = some (view q) ∧
        Authority.CanEnd h q.owner ∧ w = q.owner := by
  constructor
  · intro hit
    unfold claimAt at hit
    obtain ⟨_,here,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,read,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,same,hit⟩ := Option.bind_eq_some_iff.mp hit
    cases hit
    simp [guard,failure,Flow.endableIff] at here same
    rw [same.1] at read
    exact ⟨here.1,here.2,read,same.2,rfl⟩
  · rintro ⟨rfl,refs,read,live,rfl⟩
    simp [claimAt,refs,read,Flow.endableIff,live,guard]

theorem restore {h q}
    (ready : Authority.CanEnd h q.owner)
    (aligned : q.bytes % 8 = 0) (fits : q.bytes < 2^63) :
    (image q).bind (fun raw => claimAt h q.atSlot raw q) = some q.owner := by
  have pair := Nested.roundTrip (level := 0) (w := view q) true aligned fits rfl (.inl rfl)
  obtain ⟨raw,written,read⟩ := Option.bind_eq_some_iff.mp pair
  refine Option.bind_eq_some_iff.mpr ⟨{raw with references := [(0,q.target)]},
    by simp [image,written],exactClaim.mpr ⟨rfl,rfl,?_,ready,rfl⟩⟩
  by_cases nil : view q = Grow.nil
  · have zero := congrArg Window.base nil
    change q.target = Grow.nil.base at zero
    rw [nil] at written
    have bits : raw = ⟨"slice-header", List.replicate 16 0, []⟩ := by
      exact (Option.some.inj written).symm
    rw [bits,nil,zero]
    decide +kernel
  · have refs : raw.references = [(0,q.target)] := by
      unfold Nested.encode at written
      obtain ⟨_,_,written⟩ := Option.bind_eq_some_iff.mp written
      cases written
      simp only [Rights.mark]
      split <;> simp [nil] <;> rfl
    rw [← refs]
    exact read

theorem revoked {h : Heap} {dst raw} {q : Receipt}
    (changed : h.shared.owners.lookup q.target ≠ some q.ticket) :
    claimAt h dst raw q = none := by
  cases e : claimAt h dst raw q with
  | none => rfl
  | some w =>
    obtain ⟨_,_,_,ready,_⟩ := exactClaim.mp e
    obtain ⟨t,ticket,stored⟩ := ready.1.2.2.1
    change some q.ticket = some t at ticket
    cases ticket
    exact False.elim (changed stored)

-- Derive the new receipt from a checked transfer to an empty slot
-- or an append position. No theorem here assumes a bounded number of
-- transfers. Allocation identity and size survive every ticket change.
theorem sent {d b h w dst k after} (whereTo : Ref)
    (done : Insert d b h w dst k after) (on : d.active b = true)
    (aligned : w.size % 8 = 0) (fits : w.size < 2^63) :
    ∃ t, w.owner = some t ∧
      let q := capture whereTo w (t+1)
      after.items = dst.items ++ [q.owner] ∧
      k.shared.objects = h.shared.objects ∧
      (image q).bind (fun raw => claimAt k whereTo raw q) = some q.owner ∧
      (∀ oldAt raw, claimAt k oldAt raw (capture oldAt w t) = none) ∧
      ∀ a : Lifetime.AccessPath, Production.origin a.allocation.base = w.base →
        a.epoch = some t → ¬a.current k := by
  obtain ⟨_,_,_,recipient,put,same,owns⟩ := relayed done on
  cases done with
  | kept _ _ _ off => simp [on] at off
  | moved _ _ ready _ _ ticket held _ =>
    have eq : recipient = Flow.successor w ticket := by
      simpa [successor] using put.symm
    subst recipient
    let q := capture whereTo w (ticket+1)
    have mutable := ready.1.2.1
    have id : q.owner = Flow.successor w ticket := by
      cases w
      simp_all only [q,Receipt.owner,capture,Flow.successor]
    refine ⟨ticket,held,congrArg (fun r => dst.items ++ [r]) id.symm,rfl,?_,?_,?_⟩
    · have full : Authority.CanEnd (Flow.reissue h w.base ticket) q.owner := by
        rw [id]
        exact ⟨owns,ready.2⟩
      exact restore (q := q) full aligned fits
    · intro atOld bytes
      apply revoked
      simp [capture,reissue,Flow.reissue]
    · intro a root before
      exact Lifetime.expired root before h

theorem failed {d b h w dst k after} (done : Insert d b h w dst k after)
    (off : d.active b = false) :
    k = h ∧ after = dst ∧ ∀ address bytes q,
      claimAt k address bytes q = claimAt h address bytes q := by
  obtain ⟨rfl,rfl,_⟩ := Contracts.Containers.retained done off
  exact ⟨rfl,rfl,fun _ _ _ => rfl⟩

end Production.Standard.General.Resolved.Core.Transfer
