import P3SourceRoute
import P3SameProjectTests

namespace Production.Standard.Flow.Bridge.Tests
open PartC
open Reviewed.Tests (ask prepared)
open RequestTests (host)
set_option autoImplicit false
set_option maxHeartbeats 22000000
set_option maxRecDepth 50000

-- Independent packet and direct source readers have to find the same
-- occurrence and declaration. No values of the open bindings are used.
def sample := Blocks.header ++ "    x : int > 7\n    x = 1\n    fmt.println(x)\n}\n"
def original : Cause := ⟨"check","binding-immutable",("/p/main.thor",68,69),
  [("/p/main.thor",52,53)]⟩

def refusal (p : Platform) (x : Input) (i : Origins.Prepared) (k : Nat) :
    Option (List Cause) := do
  let img ← Syntax.config p x i
  let rd := Imports.queue (Imports.library p i.root) img
  let q := Discovery.after (Physical.effective x) rd i.root k
  guard q.pending.isEmpty
  let ts ← Syntax.trees {img with disk := q.sources} q.sources
  let ps ← Locals.pages ts
  return Locals.errors ps

def checkAt (a : ThorShipPlan.Action) := refusal host (ask sample a) (prepared sample a) 1

theorem found {p x i k errors} (entry : ThorShipReads.run (Physical.effective x)
    (Origins.prepare p (Origins.request x)) = some i)
    (hit : refusal p x i k = some errors) :
    ∃ ts ps, Syntax.Project p x ts ∧ Locals.pages ts = some ps ∧ Locals.errors ps = errors := by
  simp [refusal,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨img,config,closed,ts,tree,ps,sheets,rfl⟩ := hit
  exact ⟨ts,ps,⟨i,img,_,entry,config,Discovery.history _ _ _ k,closed,tree⟩,sheets,rfl⟩

variable {s : Origins.Specification} {a : ThorShipPlan.Action}
  (member : a ∈ [.build,.run,.vet])
  (ready : s.equipment host (Scope.profile host (prepared sample a).command))
include member ready

theorem available : starts s host (ask sample a) (prepared sample a) := by
  refine ⟨?_,Reference.Tests.store (Reference.Tests.byteValues _) _,by
    simp [prepared,Reference.Tests.selected],ready⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl <;> decide +kernel

theorem path (more : Source) : Path s more host (ask sample a) (prepared sample a) := by
  have hit : checkAt a = some [original] := by
    have control : checkAt .build = some [original] := by decide +kernel
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl <;> exact control
  obtain ⟨ts,ps,parsed,built,failed⟩ := found (available member ready).1 hit
  refine .checked parsed built ?_
  rw [Locals.Rules.start,failed]
  have canon : Reviewed.canonical (prepared sample a) = prepared sample .build := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl <;> rfl
  apply Pair.general
  · rw [canon]; decide +kernel
  · have read : (Blocks.recognize host (prepared sample .build)).map Blocks.Script.errors =
        some [original] := by decide +kernel
    obtain ⟨script,seen,err⟩ := Option.map_eq_some_iff.mp read
    unfold selected Blocks.extend
    rw [canon,seen]
    simp only [Blocks.plan,err]
    exact .denied _ _

theorem classifiedWrite (more : Source) :
    s.resources host (ask sample a) ∧
    Origins.configuration s.thor host (ask sample a) = some ((prepared sample a).settings host) ∧
    Origins.classify s.thor host (ask sample a) = .rejects original [] := by
  have lifted := result (available member ready) (path member ready more)
  have canon : Reviewed.canonical (prepared sample a) = prepared sample .build := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl <;> rfl
  have scalar : Reference.readFile host (prepared sample .build) = none := by decide +kernel
  have read : (Blocks.recognize host (prepared sample .build)).map Blocks.Script.errors =
      some [original] := by decide +kernel
  obtain ⟨script,seen,err⟩ := Option.map_eq_some_iff.mp read
  simp only [Reviewed.decideSource,canon,scalar,Blocks.extend,seen,Blocks.plan,err,resolve] at lifted
  obtain ⟨resources,cfg,ok⟩ := lifted
  refine ⟨resources,cfg,?_⟩
  cases h : Origins.classify s.thor host (ask sample a) <;> rw [h] at ok <;> try contradiction
  rw [ok.1,ok.2]

end Production.Standard.Flow.Bridge.Tests
