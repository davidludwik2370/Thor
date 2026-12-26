import P3NativeReplay

/- The whole backend history must be justified, including abandoned
   attempts before the final accepted image. The ordinal and bundle are
   those of this invocation. No successful final caller may skip a row. -/
namespace Production.Delivery.Child
open PartC Routing
open ThorInput (Bytes)
open ThorShipCall (Call retry)
open Production.Standard.Provision (binary)
set_option autoImplicit false

def Received (s : Services) (a : Attempt) (n : Nat) (c : Call) (b : Bundle) (r : Capture) :=
  ∃ image bytes, parse b.flags = some image ∧ binary a.platform c.1 = some bytes ∧
    bytes ≠ [] ∧ Scope.bytes bytes ∧
    s.launch bytes a.platform n image.settings.cwd c (b.files ++ b.resources) = some r

def Reason (s : Services) (a : Attempt) (n : Nat) (c : Call) (b : Bundle) (r : Capture) :
    Reply → Prop
  | .accepted => r.status = .exit 0 ∧ r.timedOut = false ∧ r.oversized = false ∧
      (s.diagnostics a n c b r (document c r)).errors = []
  | .serial => (s.inputs a.platform b).raw = false ∧ r.status = .unixSegmentation ∧
      r.timedOut = false ∧ r.oversized = false ∧ r.stdout = [] ∧ r.stderr = [] ∧ serialAllowed c
  | .collision => (s.inputs a.platform b).raw = false ∧
      c.2.1.contains "-use-single-module" = false ∧ (∃ code, r.status = .exit code ∧ code ≠ 0) ∧
      (∀ row ∈ rows c r, row.located = false) ∧ collision (rows c r)
  | .edits next => (s.inputs a.platform b).raw = false ∧ strict c = false ∧ fatal c = false ∧
      (∃ code, r.status = .exit code ∧ code ≠ 0) ∧
      repair b (rows c r) (s.declarations a n b) = some next
  | _ => False

theorem completed {raw c r packet} (done : choose raw c r packet = .finished) :
    r.timedOut = false ∧ r.oversized = false ∧ ∃ code, r.status = .exit code := by
  unfold choose at done
  split at done <;> try contradiction
  split at done <;> try contradiction
  split at done <;> try contradiction
  rename_i clear
  simp at clear
  split at done <;> try contradiction
  exact ⟨clear.1,clear.2,_,by assumption⟩

theorem collided {raw c r packet} (hit : choose raw c r packet = .modules) :
    collision packet := by
  unfold choose at hit
  split at hit <;> try contradiction
  split at hit
  · rename_i ok
    exact (Bool.and_eq_true_iff.mp ok).2
  · split at hit <;> try contradiction
    split at hit <;> contradiction

def tracked : Reply → Bool
  | .accepted | .collision | .serial | .edits _ => true
  | _ => false

variable {s : Services} {a : Attempt} {n : Nat} {c : Call} {b : Bundle} {reply : Reply}

theorem derived {r} (ok : (respond s a n c b r).reply = reply) (used : tracked reply) :
    Reason s a n c b r reply := by
  unfold respond conclude at ok
  dsimp only at ok
  split at ok
  · rename_i why
    cases ok
    exact serial.mp why
  · rename_i why
    cases ok
    obtain ⟨raw,modules,status,source⟩ := moduleSource why
    exact ⟨raw,modules,status,source,collided why⟩
  · cases ok; contradiction
  · rename_i why
    obtain ⟨time,size,code,h⟩ := completed why
    split at ok
    · rename_i good
      split at ok
      · rename_i clean
        cases ok
        exact ⟨eq_of_beq good,time,size,List.isEmpty_iff.mp clean⟩
      · cases ok; contradiction
    · rename_i nonzero
      split at ok
      · cases ok; contradiction
      rename_i enabled
      split at ok
      · rename_i got
        cases ok
        simp at enabled
        exact ⟨enabled.1.1,enabled.1.2,enabled.2,⟨code,h,by intro zero; simp [h,zero] at nonzero⟩,got⟩
      · cases ok; contradiction

def Explained (s : Services) (a : Attempt) (n : Nat) (c : Call) (b : Bundle) (reply : Reply) :=
  ∃ r, Received s a n c b r ∧ Reason s a n c b r reply

theorem explain (ok : (Flags.bind (integration s)).run a n c b = reply)
    (used : tracked reply) : Explained s a n c b reply := by
  change (response (Flags.adapter (integration s)) a n c b).reply = reply at ok
  unfold response at ok
  split at ok
  · cases ok; contradiction
  change (observe s a n c b).reply = reply at ok
  unfold observe at ok
  split at ok
  · rename_i image bytes parsed lookup
    split at ok
    · rename_i cap receipt
      have yes := Production.Standard.Provision.physical lookup
      exact ⟨cap,⟨image,bytes,parsed,lookup,yes.2.2.1,yes.2.2.2,receipt⟩,derived ok used⟩
    · cases ok; contradiction
  · cases ok; contradiction

inductive Ledger (s : Services) (a : Attempt) : Nat → Call → Bundle → List Invocation → Target → Prop
  | accepted {n c b history} (receipt : Explained s a n c b .accepted) :
      Ledger s a n c b history (finish b (some c) (history ++ [(c,b.files ++ b.resources)]))
  | modules {n c b history t} (receipt : Explained s a n c b .collision)
      (rest : Ledger s a (n+1) (retry c) b (history ++ [(c,b.files ++ b.resources)]) t) :
      Ledger s a n c b history t
  | serial {n c b history t} (receipt : Explained s a n c b .serial)
      (rest : Ledger s a (n+1) (serialCall c) b (history ++ [(c,b.files ++ b.resources)]) t) :
      Ledger s a n c b history t
  | rewrite {n c b history next t} (receipt : Explained s a n c b (.edits next))
      (rest : Ledger s a (n+1) c next (history ++ [(c,b.files ++ b.resources)]) t) :
      Ledger s a n c b history t

theorem ledger {raw past t} (done : Successful ((Flags.bind (integration s)).run a)
    raw n c b past t) : Ledger s a n c b past t := by
  induction done with
  | accepted receipt => exact .accepted (explain receipt rfl)
  | modules receipt _ _ _ ih => exact .modules (explain receipt rfl) ih
  | serial receipt _ _ _ ih => exact .serial (explain receipt rfl) ih
  | rewrite receipt _ _ _ ih => exact .rewrite (explain receipt rfl) ih

theorem checked {t} (done : execute (sender (Flags.bind (integration s))) a b = .done t) :
    generationOnly t ∨ ∃ first, Ledger s a 0 first b [] t := by
  have issued := (deliveredResult done).1
  unfold Launched at issued
  split at issued
  · subst t; exact .inl ⟨rfl,rfl⟩
  · exact .inr ⟨_,ledger issued⟩

end Production.Delivery.Child
