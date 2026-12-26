import P3GeneralRowAccounts

namespace Production.Standard.General.History.Origins
open Contracts.Rows.Caller
set_option autoImplicit false

variable {code : List Op} {r : Row} {names : Names}

theorem mandatoryName (bound : bindings code r = some names)
    (plain : r.op = none) (allocated : r.after.next ≠ r.before.next) :
    ∃ site w key, names = [(key,w)] ∧ r.site = some site ∧
      unique code (allocation site w.base.object) = some key ∧
      w.base.generation = r.before.next ∧ w.owns r.after.shared := by
  unfold bindings at bound
  rw [plain] at bound
  simp only [allocated,↓reduceIte] at bound
  obtain ⟨w,found,more⟩ := Option.bind_eq_some_iff.mp bound
  obtain ⟨p,atSite,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨key,one,more⟩ := Option.bind_eq_some_iff.mp more
  cases more
  exact ⟨p,w,key,rfl,atSite,one,(issuedOwner found).2⟩

theorem mandatoryTransfer {w} (bound : bindings code r = some names)
    (op : r.op = some (.transfer w)) :
    ∃ path site t key, r.routes = [path] ∧ path.allocation = w ∧ r.site = some site ∧
      w.owner = some t ∧ unique code (destination site path.localSlot) = some key ∧
      names = [(key,Flow.successor w t)] ∧ Authority.CanEnd r.after (Flow.successor w t) := by
  unfold bindings at bound
  simp only [op] at bound
  split at bound <;> try contradiction
  rename_i path eq
  obtain ⟨p,atSite,more⟩ := Option.bind_eq_some_iff.mp bound
  obtain ⟨t,ticket,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨key,one,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,ok,more⟩ := Option.bind_eq_some_iff.mp more
  cases more
  simp [guard,failure,Flow.endableIff] at ok
  exact ⟨path,p,t,key,eq,ok.1,atSite,ticket,one,rfl,ok.2⟩

-- Keep reachability, normal termination and cleanup distinct. In
-- particular an empty event list is never a substitute for an absent
-- path. All three checks use exactly the same sequence of moves.
structure Receipt where
  events : Log
  result : Flow.Answer

def checkOne (scripts : Scripts) (e : Entry) (steps : Nat) (one : List Op) :
    Option Receipt := do
  let (rows,answer) ← replay scripts e steps one
  guard (answer.result == .returned [])
  let events ← discharged one rows
  return ⟨events,answer⟩

def checkAll (scripts : Scripts) (e : Entry) (steps : Nat) : Option (List Receipt) := do
  guard (!scripts.isEmpty)
  scripts.mapM (checkOne scripts e steps)

variable {scripts : Scripts} {e : Entry} {steps : Nat} {receipt : Receipt}

theorem oneHistory (hit : checkOne scripts e steps code = some receipt) :
    replay scripts e steps code = some (receipt.events.map Prod.fst,receipt.result) ∧
    receipt.result.result = .returned [] ∧
    Pure.Tracked ⟨Literal.initial,1⟩ [] receipt.events [] ∧
    ∀ x ∈ receipt.events, bindings code x.1 = some x.2 := by
  unfold checkOne at hit
  obtain ⟨⟨rows,answer⟩,run,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,normal,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨events,paid,rest⟩ := Option.bind_eq_some_iff.mp rest
  cases rest
  obtain ⟨same,tracked,exactNames⟩ := noDebt paid
  simp [guard,failure] at normal
  exact ⟨by simpa [same] using run,normal,tracked,exactNames⟩

theorem allHistories {rs} (done : checkAll scripts e steps = some rs) :
    Vetting.Safe (Flow.memory (machine scripts e)) ∧ scripts.length = rs.length ∧
    ∀ i : Nat, scripts[i]?.bind (checkOne scripts e steps) = rs[i]? := by
  unfold checkAll at done
  obtain ⟨_,nonempty,hit⟩ := Option.bind_eq_some_iff.mp done
  have order := position hit
  refine ⟨allPaths ?_ ?_,order⟩
  · rintro rfl; contradiction
  intro one mem
  obtain ⟨i,chosen⟩ := List.mem_iff_getElem?.mp mem
  have bound := (List.getElem?_eq_some_iff.mp chosen).choose
  have small : i < rs.length := order.1 ▸ bound
  have eq := order.2 i
  rw [chosen,List.getElem?_eq_getElem small] at eq
  have result : checkOne scripts e steps one = some rs[i] := eq
  exact ⟨steps,_,(Recorded.exactTrace (oneHistory result).1).1⟩

def checkSource (w : ThorShipReads.World) (p : PartC.Platform) (i : Production.Origins.Prepared)
    (scan steps : Nat) : Option (List Receipt) := do
  let .accepted hs plans ← Packages.rowDecision w p i scan | none
  checkAll plans (invoke hs) steps

theorem certified {w p i scan rs}
    (ok : checkSource w p i scan steps = some rs) :
    ∃ hs plans, Packages.rowDecision w p i scan = some (.accepted hs plans) ∧
      Vetting.Safe (Flow.memory (machine plans (invoke hs))) ∧
      plans.length = rs.length ∧
      ∀ j : Nat, plans[j]?.bind (checkOne plans (invoke hs) steps) = rs[j]? := by
  unfold checkSource at ok
  obtain ⟨j,selected,done⟩ := Option.bind_eq_some_iff.mp ok
  cases j with
  | invalid => contradiction
  | accepted hs plans => exact ⟨hs,plans,selected,allHistories done⟩

end Production.Standard.General.History.Origins
