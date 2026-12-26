import ThorJoinShared

/- A collision can change the module strategy at most once. Mapped
   warnings can change file contents repeatedly, so a later invocation
   needs a proof for its new bytes, not just the first command. -/
namespace ThorJoinRetry
open ThorShipCall (Call retry)
open ThorPrintSplice (applyEdits plan Patch)
open ThorPrintCuts (interval sorted)
open ThorPrintBoundary (extract)
open ThorInput (Bytes)

inductive Response where
  | success | failed | collision | cancelled | timeout | overflow | unused
  deriving DecidableEq, Repr

inductive Next where
  | stop | modules | rewrite
  deriving DecidableEq, Repr

-- unused denotes a nonempty mappable batch with no other errors.
def next (c : Call) (strict warnings : Bool) : Response → Next
  | .collision => if c.2.1.contains "-use-single-module" then .stop else .modules
  | .unused => if strict || warnings then .stop else .rewrite
  | _ => .stop

theorem blocked (c strict warnings) :
    next (retry c) strict warnings .collision = .stop ∧
    next c true warnings .unused = .stop ∧ next c strict true .unused = .stop := by
  simp [retry,next]

theorem terminal {c strict warnings reason} (h : next c strict warnings reason ≠ .stop) :
    (reason = .collision ∧ c.2.1.contains "-use-single-module" = false) ∨
    (reason = .unused ∧ strict = false ∧ warnings = false) := by
  cases reason <;> simp_all [next] <;> split at h <;> simp_all

abbrev Window := Bytes × Nat × Nat
def slice (w : Window) := extract w.1 w.2.1 w.2.2

inductive Retries (strict warnings : Bool) : Call → Window → Call → Window → Prop
  | done (c x) : Retries strict warnings c x c x
  | modules {c x final y} (go : next c strict warnings .collision = .modules)
      (rest : Retries strict warnings (retry c) x final y) :
      Retries strict warnings c x final y
  | rewrite {c} {raw : Bytes} {a b final y} (edits : List (Patch Nat))
      (go : next c strict warnings .unused = .rewrite)
      (ordered : sorted 0 raw.length (plan edits)) (width : a < b) (valid : b ≤ raw.length)
      (apart : ∀ e ∈ edits, e.2.1 ≤ a ∨ b ≤ e.1)
      (rest : Retries strict warnings c (applyEdits raw 0 edits, interval (plan edits) a b) final y) :
      Retries strict warnings c (raw,a,b) final y

theorem preserved {strict warnings c x final y} (ok : Retries strict warnings c x final y) :
    (final = c ∨ (final = retry c ∧ c.2.1.contains "-use-single-module" = false)) ∧
    slice y = slice x := by
  induction ok with
  | done => exact ⟨.inl rfl,rfl⟩
  | modules go _ ih =>
    simp [next] at go
    obtain ⟨eq,eq'⟩ := ih
    rcases eq with eq | ⟨_,bad⟩
    · exact ⟨.inr ⟨eq,by simpa using go⟩,eq'⟩
    · simp [retry] at bad
  | @rewrite c raw a b final y edits _ ordered width valid apart _ ih =>
    obtain ⟨size,same⟩ := ThorPrintSplice.retain ordered (Nat.zero_le _) width valid apart
    have sep := Bool.eq_false_iff.mpr (show ¬ (a == b) = true by simp; omega)
    refine ⟨ih.1,ih.2.trans ?_⟩
    simp only [slice,extract,interval,sep,size,Nat.add_sub_cancel_left,same]

theorem consumer {strict warnings c x final y} (ok : Retries strict warnings c x final y) :
    final.1 = c.1 ∧ final.2.2 = c.2.2 ∧ slice y = slice x := by
  obtain ⟨eq,same⟩ := preserved ok
  rcases eq with rfl | ⟨rfl,_⟩
  · exact ⟨rfl,rfl,same⟩
  · exact ⟨(ThorShipCall.preserves c).1,(ThorShipCall.preserves c).2.1,same⟩

end ThorJoinRetry
