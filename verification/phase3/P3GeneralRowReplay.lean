import P3GeneralRowOrigins
import P3PackageLink

namespace Production.Standard.General.History.Origins
open Contracts.Rows.Caller Agreement
set_option autoImplicit false

abbrev Scripts := List (List Op)

def start (scripts : Scripts) (external : Entry) : Flow.Config (machine scripts external) :=
  (⟨Literal.initial,1⟩,State.start (scripts.map beginCode))

variable {scripts : Scripts} {external : Entry} {code : List Op}

theorem initial (scripts : Scripts) (e : Entry) :
    Flow.Entry (machine scripts e) (start scripts e) :=
  ⟨[],[],Flow.emptyInput,rfl⟩

-- The first, silent choice belongs to the existing machine. No
-- extra entry point for the ownership history may be introduced.
theorem picked (selected : code ∈ scripts) (e : Entry) :
    ∃ move, Flow.Tried (machine scripts e) (start scripts e) move ∧
      move.access = none ∧ move.after = beginState scripts e code := by
  have mem : beginCode code ∈ scripts.map beginCode := List.mem_map_of_mem selected
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
  refine ⟨⟨none,none,none,beginState scripts e code⟩,⟨i,?_⟩,rfl,rfl⟩
  cases scripts with
  | nil => contradiction
  | cons x xs =>
    simp only [start,machine,next,List.map_cons,Flow.perform,Sum.inr.injEq] at *
    rw [hit]
    rfl

def replay (scripts : Scripts) (e : Entry) (n : Nat) (code : List Op) :=
  Recorded.collect (m := machine scripts e) (paths code) n (beginState scripts e code)

theorem reached {n xs ans} (selected : code ∈ scripts)
    (run : replay scripts external n code = some (xs,ans)) :
    authorized xs ∧ connected ⟨Literal.initial,1⟩ xs ∧
    (finish ⟨Literal.initial,1⟩ xs).shared = ans.shared ∧
    ∃ last sites, Vetting.Reach (Flow.memory (machine scripts external)) last sites ∧
      Segment (paths code) (beginState scripts external code) xs last ∧
      Flow.first (m := machine scripts external) last = .inl ans.result := by
  obtain ⟨_,good,last,trace,stop,result⟩ := Recorded.exactTrace run
  obtain ⟨move,tried,empty,same⟩ := picked selected external
  have first : Vetting.Reach (Flow.memory (machine scripts external))
      (beginState scripts external code) ([] ++ move.site.toList) :=
    .next (s := Flow.memory (machine scripts external)) (op := none)
      (.start (initial _ _)) ⟨move,tried,rfl,empty,same⟩ (by intro a he; contradiction)
  have regular := chain trace
  exact ⟨good,regular.1,(congrArg Heap.shared regular.2).trans result,
    last,_,reachable trace first,trace,stop⟩

abbrev Report := List (List Row × Flow.Answer)

def alternatives (scripts : Scripts) (e : Entry) (n : Nat) : Option Report := do
  guard (!scripts.isEmpty)
  scripts.mapM (replay scripts e n)

theorem position {α β : Type} {f : α → Option β} {xs ys}
    (hit : List.mapM f xs = some ys) :
    xs.length = ys.length ∧ ∀ i : Nat, xs[i]?.bind f = ys[i]? := by
  induction xs generalizing ys with
  | nil =>
    cases hit
    exact ⟨rfl,fun _ => rfl⟩
  | cons a more ih =>
    rw [List.mapM_cons] at hit
    obtain ⟨x,run,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨vs,tail,rest⟩ := Option.bind_eq_some_iff.mp rest
    cases rest
    obtain ⟨len,placed⟩ := ih tail
    refine ⟨congrArg Nat.succ len,?_⟩
    intro i
    cases i with
    | zero => exact run
    | succ j => simpa using placed j

theorem every {n results}
    (done : alternatives scripts external n = some results) :
    scripts ≠ [] ∧ ∀ one ∈ scripts, ∃ x ∈ results, replay scripts external n one = some x := by
  unfold alternatives at done
  obtain ⟨_,nonempty,hit⟩ := Option.bind_eq_some_iff.mp done
  refine ⟨?_,?_⟩
  · rintro rfl
    contradiction
  intro one mem
  obtain ⟨i,found⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨len,placed⟩ := position hit
  have small := (List.getElem?_eq_some_iff.mp found).choose
  have bound : i < results.length := len ▸ small
  have eq := placed i
  rw [found,List.getElem?_eq_getElem bound] at eq
  exact ⟨_,List.getElem_mem bound,eq⟩

-- Cover every script, including allocator refusal. The fixed-step
-- certificate is sufficient for safety, never necessary for validity.
theorem verified {n results} (done : alternatives scripts external n = some results) :
    Vetting.Safe (Flow.memory (machine scripts external)) := by
  obtain ⟨present,all⟩ := every done
  apply allPaths present
  intro code mem
  obtain ⟨⟨xs,ans⟩,_,observed⟩ := all code mem
  exact ⟨n,ans,(Recorded.exactTrace observed).1⟩

def source (w : ThorShipReads.World) (p : PartC.Platform) (i : Production.Origins.Prepared)
    (scan steps : Nat) : Option Report := do
  let .accepted hs plans ← Packages.rowDecision w p i scan | none
  alternatives plans (invoke hs) steps

theorem fromSource {w p i scan steps results}
    (done : source w p i scan steps = some results) :
    ∃ hs scripts, Packages.rowDecision w p i scan = some (.accepted hs scripts) ∧
      Vetting.Safe (Flow.memory (machine scripts (invoke hs))) ∧
      ∀ one ∈ scripts, ∃ x ∈ results, replay scripts (invoke hs) steps one = some x := by
  unfold source at done
  obtain ⟨j,selected,done⟩ := Option.bind_eq_some_iff.mp done
  cases j with
  | invalid => contradiction
  | accepted hs plans => exact ⟨hs,plans,selected,verified done,(every done).2⟩

end Production.Standard.General.History.Origins
