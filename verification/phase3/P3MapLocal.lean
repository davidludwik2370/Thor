import P3MapEffect
import P3FlowChecks

/- Check every offered next move along local paths. Failure of this
   sufficient check says nothing about safety. In particular it does
   not collapse a possible remote execution into a serial one. -/
namespace Production.Standard.Calls.Mapping
open PartC Flow Vetting
set_option autoImplicit false

def localOnly : Mode → Bool
  | .busy _ t => t.remote.isEmpty
  | .parent s =>
    match s.frame.scopes with
    | ⟨.scan _ c (.fork k)::_,_⟩::_ => c.input.size / 8 ≤ 1 || k == 1
    | _ => true

theorem deterministicLaunch (s : State) (choice : Nat) (one : localOnly (.parent s)) :
    launch s choice = launch s 0 := by
  unfold launch
  congr 1
  funext _
  split
  · rename_i p c k tail deferred outside head
    simp only [localOnly,head] at one
    have unique : ∀ z, count (c.input.size / 8) k (resources (c.input.size / 8) z) =
        if k < 0 then none else if c.input.size / 8 = 0 then some 0 else some 1 := by
      intro z
      simp only [count,ThorParallel.workers]
      simp only [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at one
      split
      · rfl
      split
      · rfl
      have cap (n : Nat) (pos : n > 0) (limited : n ≤ 1 ∨ k = 1) (cpu : Int) :
          min n (max 1 (if k = 0 then cpu else k).toNat) = 1 := by
        split <;> omega
      rw [cap _ (by omega) one,ite_self]
    cases c.output <;> simp only [unique] <;>
      split <;> try split
    all_goals simp [assign,ThorParallel.localRun,ThorParallel.remote]
  · rfl

private theorem progress {fs : Package} {s : State} {fail : Bool} :
    single fs s fail = single fs s false ∨
    ∃ p why, single fs s fail = .stop (.trapped p why) := by
  cases fail
  · exact .inl rfl
  · simp only [single,Bool.false_eq_true,ite_true,ite_false]
    split
    · exact .inr ⟨_,_,rfl⟩
    · exact .inl rfl

private theorem continuesOrStops (fs : Package) (s : Mode) (one : localOnly s) (ch : Nat) :
    drive fs s ch = drive fs s 0 ∨ ∃ p why, drive fs s ch = .stop (.trapped p why) := by
  cases s with
  | parent s =>
    simp only [drive,deterministicLaunch s ch one]
    cases launch s 0 with
    | some => exact .inl rfl
    | none =>
      rcases progress (fs := fs) (s := s) (fail := ch % 2 == 1) with same | ⟨p,why,trap⟩
      · left; rw [same]; rfl
      · right; exact ⟨p,why,by rw [trap]; rfl⟩
  | busy after t =>
    have gone : t.remote = [] := by simpa [localOnly] using one
    simp only [drive,tick,gone,List.getElem?_nil]
    cases t.caller with
    | nil => exact .inl rfl
    | cons s rest =>
      simp only [List.isEmpty_cons,Bool.false_eq_true,ite_false,List.length_nil,
        Nat.zero_add,Nat.div_one,advanceLane]
      rcases progress (fs := fs) (s := s) (fail := ch % 2 == 1) with same | ⟨p,why,trap⟩
      · left; rw [same]; rfl
      · right; exact ⟨p,why,by rw [trap]; rfl⟩

variable {fs : Package}

-- Check the next heap access only after excluding alternative
-- continuations. A trap is terminal, so it needs no heap successor.
def checked : Nat → Config (machine fs) → Bool
  | 0,_ => false
  | n+1,q => localOnly q.2 && match first q with
    | .inl _ => true
    | .inr e => passes q.1 e.access && checked n e.after

theorem unchanged (bs : ThorInput.Bytes) (n) (q : Config (machine fs)) :
    checked n (outside bs q) = checked n q := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    rw [checked,checked,changeStep]
    cases first q with
    | inl => rfl
    | inr e =>
      have eq : passes (outside bs q).1 e.access = passes q.1 e.access := by
        unfold passes
        cases e.access with
        | none => rfl
        | some a => cases a <;> rfl
      simp only [Sum.map,Sum.elim,Function.comp_apply,eq,ih]
      rfl

theorem everyContinuation {q : Config (machine fs)} {e : Move (machine fs)}
    (one : localOnly q.2) (attempt : Tried (machine fs) q e) : first q = .inr e := by
  obtain ⟨choice,used⟩ := attempt
  change perform _ q.1 (drive fs q.2 choice) = .inr e at used
  rcases continuesOrStops fs q.2 one choice with same | ⟨p,why,trap⟩
  · rw [same] at used
    exact used
  · rw [trap] at used
    contradiction

theorem invariantLocal (nonempty : ∃ q, Entry (machine fs) q)
    (starts : ∀ q, Entry (machine fs) q → ∃ n, checked n q) :
    Safe (memory (machine fs)) := by
  apply byInvariant (inv := fun q => ∃ n, checked (fs := fs) n q)
  refine ⟨nonempty,starts,?_⟩
  rintro q ⟨n,hit⟩ site op r ⟨edge,tried,rfl,rfl,rfl⟩
  cases n with
  | zero => contradiction
  | succ n =>
    change Config (machine fs) at q
    change checked (fs := fs) (n+1) q = true at hit
    rw [checked,Bool.and_eq_true] at hit
    have seen := everyContinuation hit.1 tried
    rw [seen] at hit
    obtain ⟨legal,next⟩ := Bool.and_eq_true_iff.mp hit.2
    exact ⟨passesIff.mp legal,n,next⟩

end Production.Standard.Calls.Mapping
