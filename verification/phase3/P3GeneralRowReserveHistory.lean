import P3GeneralRowFirstBlock

namespace Production.Standard.General.History.Origins.Storage.Growth
open Contracts.Rows.Caller
set_option autoImplicit false

def check (code : List Op) : Origins.Names → Log → Option Unit
  | _, [] => some ()
  | prior, (r,names)::tail => do
    audit code prior r names
    let more ← Storage.inspect code prior r names tail
    check code more tail

variable {code : List Op} {prior names : Origins.Names} {r : Row} {tail : Log}

theorem checkedAt {events : Log} {n : Nat}
    (ok : check code prior events = some ())
    (step : events.drop n = (r,names)::tail) :
    ∃ prev, earlier code n prior events = some prev ∧ audit code prev r names = some () := by
  induction n generalizing events prior with
  | zero =>
    simp only [List.drop_zero] at step
    subst events
    rw [check] at ok
    obtain ⟨⟨⟩,present,_⟩ := Option.bind_eq_some_iff.mp ok
    exact ⟨_,rfl,present⟩
  | succ n ih =>
    cases events with
    | nil => simp at step
    | cons x xs =>
      rw [check] at ok
      obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨more,pass,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨prev,seen,hit⟩ := ih ok (by simpa using step)
      exact ⟨prev,by simp [earlier,pass,seen],hit⟩

theorem relocation {old} (hit : audit code prior r names = some ())
    (op : r.op = some (.relocate old)) :
    ∃ dst p fresh v out, r.routes = [direct dst old []] ∧ r.site = some p ∧
      instruction p dst (prefixOf prior dst).length code ∧ issued r = some fresh ∧
      Resize r old fresh (prefixOf prior dst) v out := by
  unfold audit at hit
  simp only [op] at hit
  obtain ⟨p,site,hit⟩ := Option.bind_eq_some_iff.mp hit
  split at hit <;> try contradiction
  rename_i a path
  obtain ⟨_,route,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,opCode,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨fresh,run,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨v,out,resize⟩ := moved run
  simp [guard,failure] at route opCode hit
  exact ⟨_,p,fresh,v,out,path.trans (congrArg (fun z => [z]) route.1),site,opCode,hit,resize⟩

theorem first {p dst w} (hit : audit code prior r [(dst,w)] = some ())
    (plain : r.op = none) (site : r.site = some p)
    (script : .grow p dst 0 (capacity 0) ∈ code) :
    create r dst (prefixOf prior dst) = some w := by
  have relevant : code.any (fun op => match op with
      | .grow q key .. => decide (q = p ∧ key = dst)
      | _ => false) := List.any_eq_true.mpr ⟨_,script,by simp⟩
  unfold audit at hit
  simp only [plain,site] at hit
  obtain ⟨_,same,hit⟩ := Option.bind_eq_some_iff.mp hit
  cases same
  split at hit
  case isFalse h => exact False.elim (h relevant)
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨fresh,ok,hit⟩ := Option.bind_eq_some_iff.mp hit
  simp [guard,failure] at hit
  exact hit.symm ▸ ok

end Production.Standard.General.History.Origins.Storage.Growth
