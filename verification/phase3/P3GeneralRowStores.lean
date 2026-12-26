import P3GeneralRowDestination

namespace Production.Standard.General.History.Origins.Storage
open Contracts.Rows.Caller
set_option autoImplicit false

-- Each member records a historical installation, not the current
-- contents after cleanup. Look at the immediate successor even if
-- intervening events would have the same final heap.
def collect (code : List Op) : Names → Log → Option Names
  | prior, [] => some prior
  | prior, (r,names)::tail => do
    let later ← inspect code prior r names tail
    collect code later tail

variable {code : List Op} {prior final : Names} {r : Row} {names : Names} {tail : Log}

theorem nextStep (ok : collect code prior ((r,names)::tail) = some final) :
    ∃ later, inspect code prior r names tail = some later ∧
      collect code later tail = some final := by
  rw [collect] at ok
  exact Option.bind_eq_some_iff.mp ok

theorem transferStep {w dst new a p}
    (ok : collect code prior ((r,[(dst,new)])::tail) = some final)
    (move : r.op = some (.transfer w)) (path : r.routes = [a]) (site : r.site = some p) :
    (subscript code p a.localSlot dst = some none ∧ collect code prior tail = some final) ∨
    ∃ i u more rest, subscript code p a.localSlot dst = some (some i) ∧
      tail = (u,more)::rest ∧ installed r u p dst w new (prefixOf prior dst) i = some () ∧
      collect code (prior ++ [(dst,new)]) tail = some final := by
  obtain ⟨later,checked,further⟩ := nextStep ok
  unfold inspect at checked
  simp only [move,path,site] at checked
  obtain ⟨_,atSite,checked⟩ := Option.bind_eq_some_iff.mp checked
  cases atSite
  obtain ⟨idx,chosen,checked⟩ := Option.bind_eq_some_iff.mp checked
  cases idx with
  | none =>
    cases checked
    exact .inl ⟨chosen,further⟩
  | some i =>
    cases tail with
    | nil => contradiction
    | cons x rest =>
      obtain ⟨⟨⟩,stored,checked⟩ := Option.bind_eq_some_iff.mp checked
      cases checked
      exact .inr ⟨i,x.1,x.2,rest,chosen,rfl,stored,further⟩

-- The history at a transfer is the result of scanning the actual
-- prefix, including the next row when this prefix ends in a transfer.
def earlier (code : List Op) (limit : Nat) (prior : Names) (events : Log) : Option Names :=
  match limit, events with
  | 0, _ => some prior
  | _+1, [] => none
  | n+1, (r,names)::tail => do
    let later ← inspect code prior r names tail
    earlier code n later tail

theorem splitAt {events : Log} {n : Nat} (ok : collect code prior events = some final)
    (atRow : events.drop n = (r,names)::tail) :
    ∃ prev, earlier code n prior events = some prev ∧
      collect code prev ((r,names)::tail) = some final := by
  induction n generalizing prior events with
  | zero =>
    simp only [List.drop_zero] at atRow
    exact ⟨prior,rfl,atRow ▸ ok⟩
  | succ n ih =>
    cases events with
    | nil => simp at atRow
    | cons x xs =>
      obtain ⟨later,checked,further⟩ := nextStep ok
      obtain ⟨prev,upTo,rest⟩ := ih further (by simpa using atRow)
      exact ⟨prev,by simp [earlier,checked,upTo],rest⟩

end Production.Standard.General.History.Origins.Storage
