import P3GeneralAgreement
import P3GeneralExitCases

namespace Production.Standard.General.Agreement.Cases
open PartC Control Control.Cases Lifetime History
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def start := Production.Authority.enter Literal.initial []
def pair := claim start 7 5 (Pilot.encode 4)
def x := stamp pair.2 (slot (key 2) false 0) [] pair.1
def later := Flow.reissue pair.2 pair.1.base 5
def moved := stamp later (slot (key 3) false 0) [] (Flow.successor pair.1 5)

theorem oldAndNew :
    ¬x.read later 0 8 ∧ moved.current later ∧ moved.allocation.owns later.shared ∧
    readable later pair.1 0 8 = readable pair.2 pair.1 0 8 := by
  exact ⟨oldBorrow (r := pair.1.base) (ticket := 5) rfl rfl _ _ _,rfl,
    ⟨rfl,rfl,⟨6,rfl,rfl⟩,⟨Pilot.encode 4,rfl,rfl⟩⟩,rfl⟩

def before := Pure.Debt.mk pair.1.base (site 1)
def owner := Pure.Delivery.mk pair.1 pair.1
theorem named :
    Pure.Valid start pair.2 pair.2 [before] [owner] ∧
    ¬Pure.Valid start pair.2 pair.2 [before] [] ∧
    ¬Pure.Valid start pair.2 pair.2 [before] [owner,owner] ∧
    ¬Pure.Valid pair.2 pair.2 pair.2 [] [owner] := by
  have good : Pure.sourceOwner start pair.2 pair.1 :=
    ⟨by decide,rfl,rfl,⟨5,rfl,rfl⟩,⟨Pilot.encode 4,rfl,rfl⟩⟩
  have each : ∀ d ∈ [owner], Pure.sourceOwner start pair.2 d.original := by
    intro d mem
    obtain rfl := List.mem_singleton.mp mem
    exact good
  refine ⟨⟨?_,each,?_,by simp⟩,?_,?_,?_⟩
  · intro d mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨pair.1,by simp [owner],rfl⟩
  · intro d mem
    obtain rfl := List.mem_singleton.mp mem
    exact good
  · exact fun h => Pure.missing h (List.mem_singleton_self before) (by simp)
  · exact fun h => by simpa using h.separate
  · exact fun h => Pure.borrowed h (List.mem_singleton_self owner) (by decide)

def answerFlag : Outcome := ⟨site 10,4,slot (key 5) false 4,"ok",0,true⟩
def test : Contracts.Condition := ⟨"ok",true⟩
theorem guards :
    evidence answerFlag answerFlag test ∧
    ¬evidence answerFlag {answerFlag with activation := 5} test ∧
    ¬evidence answerFlag {answerFlag with revision := 1} test ∧
    ¬matchesGuard (some answerFlag) (some ⟨"ok",false⟩) := by
  exact ⟨⟨rfl,answerFlag,rfl,rfl,rfl⟩,stale (Or.inr (Or.inl (by decide))) _,
    stale (Or.inr (Or.inr (Or.inr (by decide)))) _,by simp [matchesGuard,answerFlag]⟩

def paid : Row := ⟨site 1,pair.2,some (.release pair.1),retire pair.2 pair.1.base,[x]⟩
def finishFrame (xs : List Row) : Frame :=
  ⟨start,pair.2,[],xs,none,[],[(⟨"",site 4,.flat⟩,x)]⟩
def owned : Contracts.Summary :=
  ⟨[],[⟨⟨"",site 4,.flat⟩,⟨.returnOwned,[],none,site 19⟩,.owned⟩]⟩
theorem caller :
    accounts owned (finishFrame [paid]) [] ∧
    accounts owned (finishFrame []) [pair.1] ∧
    ¬accounts owned (finishFrame []) [] := by
  refine ⟨⟨[],.more (t := []) rfl (.done _),by simp [Pure.settled]⟩,
    ⟨_,.done _,?_⟩,?_⟩
  · exact fun _ mem => ⟨pair.1,List.mem_singleton_self _,by
      obtain rfl := List.mem_singleton.mp mem
      rfl⟩
  · rintro ⟨unpaid,walk,ok⟩
    cases walk
    exact (List.not_mem_nil (ok _ (List.mem_singleton_self _)).choose_spec.1)

def deferred (own : Bool) : Code :=
  localCell 0 fun w =>
    let body := Term.ensure (result w 5 false) (fun _ => inc w 2)
    if own then Pure.promote body (get w (fun v => values [v]))
      (fun vs => one vs mark) (emit 9)
    else body

def closeLast : Code :=
  localCell 1 fun w => sequence (set w 3)
    (Pure.scopedOwner 10 (set w 7) (get w (fun v => values [v]))
      (fun allocator final => sequence (emit allocator) (emit final)))

theorem cleanup :
    ok (deferred false) [5] (.returned [Pilot.encode 5]) ∧
    ok (deferred true) [5,7,9] (.returned [Pilot.encode 7]) ∧
    ¬ok (deferred true) [5,5,9] (.returned [Pilot.encode 5]) ∧
    ok closeLast [10,7] ∧ ¬ok closeLast [10,3] ∧
    (Pure.endBody false (fun _ => skip) (.value [mark 1])).isNone ∧
    (Pure.endBody true (fun _ => skip) (.value [mark 1])).isSome := by decide +kernel

end Production.Standard.General.Agreement.Cases
