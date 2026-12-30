import VtAlternative

namespace Practical.Verdicts.Routes
open PartC Production Production.Standard Flow Vetting
set_option autoImplicit false

open Table
variable {m : Machine}

-- Charge each candidate for all its states, even if checking it
-- short-circuits. A later candidate inherits only the cost.
def debit (spent : Nat) (t : Table m) := {t with alreadySpent := max spent t.alreadySpent}

def choose : Nat → List (Table m) → Option (Table m)
  | _,[] => none
  | spent,t::ts =>
    let here := debit spent t
    if work here > budget then none
    else if check here then some here else choose (work here) ts

theorem selected {c : Table m} {ts spent} (ok : choose spent ts = some c) :
    check c ∧ spent ≤ c.alreadySpent ∧ work c ≤ 4096 ∧
      ∃ t ∈ ts, c = debit c.alreadySpent t := by
  induction ts generalizing spent with
  | nil => contradiction
  | cons t rest ih =>
    simp only [choose] at ok
    split at ok
    · contradiction
    · split at ok
      · rename_i yes
        cases ok
        exact ⟨yes,Nat.le_max_left ..,limit yes,t,.head _,by simp [debit,Nat.max_assoc]⟩
      · obtain ⟨yes,prior,cap,u,inside,eq⟩ := ih ok
        have charge : spent ≤ work (debit spent t) :=
          Nat.le_trans (Nat.le_max_left ..) (Nat.le_add_right _ _)
        exact ⟨yes,Nat.le_trans charge prior,cap,u,.tail _ inside,eq⟩

def route (spent : Nat) (ts : List (Table m)) : Alternative.Proof m :=
  match choose spent ts with
  | none => .absent
  | some t => .table t

theorem paid {ts : List (Table m)} {spent}
    (got : Alternative.check (route spent ts)) :
    ∃ c, choose spent ts = some c ∧ Safe (memory m) ∧
      spent ≤ c.alreadySpent ∧ work c ≤ 4096 ∧ ∀ q, Entry m q → cover c q := by
  unfold route at got
  split at got
  · contradiction
  · rename_i c h
    obtain ⟨ok,prior,cap,_⟩ := selected h
    exact ⟨c,h,Table.sound ok,prior,cap,fun _ => everyStart ok⟩

theorem noRestart {ts : List (Table m)} {spent}
    (over : 4096 ≤ spent) : ¬Alternative.check (route spent ts) := by
  intro ok
  obtain ⟨c,hit,_,charge,limit,_⟩ := paid ok
  obtain ⟨yes,_⟩ := selected hit
  obtain ⟨s⟩ := region yes
  obtain ⟨q,entry⟩ := Option.isSome_iff_exists.mp s.starts
  obtain ⟨r,inside,found⟩ := member (everyStart yes ⟨_,_,Path.admitIff.mp entry⟩)
  have pos : 0 < (c.rows.flatMap Row.states).length :=
    List.length_pos_iff.mpr (List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨r,inside,found⟩))
  unfold Table.work at limit
  omega

end Practical.Verdicts.Routes
