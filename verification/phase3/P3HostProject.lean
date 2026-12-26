import P3ProjectReplay

namespace Production.Standard.Packages.Replay
open PartC Flow
open RequestTests (host)
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 35000000

def failure (fs : Files) (n jobs : Nat) : Option Cause := do
  let g ← inspect fs n
  guard (g.code.flatMap (fun f => f.2.errors)).isEmpty
  Stage.rejection jobs (Stage.schedule g.code)

theorem atDemand {t : Tools} {more : Flow.Source} {a : Attempt} {fs n jobs act c}
    (hit : failure fs n jobs = some c)
    (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (member : act ∈ modes)
    (ready : t.equipment host (Production.Scope.profile host (input fs act).command)) :
    Reviewed.Denial t a (ask fs act) [c] := by
  simp [failure,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨g,h,clean,why⟩ := hit
  have errors : g.code.flatMap (fun f => f.2.errors) = [] := by simpa using clean
  have bad := selection (env := t.equipment) h more member ready
  rw [Program.plan,errors,Stage.rejects why,Option.map_some] at bad
  have req : Client.Request (ask fs act) (input fs act).command act := by
    simp only [modes,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl <;> exact ⟨rfl,rfl,rfl⟩
  rw [← platform] at bad
  exact Reviewed.denial correct fair bad member req

namespace Cases

def files (flag : String) : Files :=
  [("helper.thor","package main\npair :: proc() -> (int, int, bool) { return 3, 4, " ++ flag ++
     " }\nf :: proc() -> int { a,b := pair() or_panic; return a+b }\n"),
   ("main.thor","package main\nmain :: proc() { x := #run f() }\n")]
def primary : Site := ("/p/main.thor",35,43)
def secondary : Site := ("/p/helper.thor",99,114)
def problem : Cause := ⟨"comptime","host-failure",primary,[secondary]⟩

theorem reached : failure (files "false") 1 180 = some problem := by decide +kernel
example : failure (files "false") 1 0 = none := by decide +kernel
example : failure (files "true") 1 180 = none := by decide +kernel
example : trial (files "true") 1 180 80 = some [] := by decide +kernel
example : trial (files "false") 1 180 80 = none := by decide +kernel
example : failure (files "false") 1 180 ≠ some {problem with related := []} := by
  rw [reached]
  decide +kernel

theorem rejected {t : Tools} {more : Flow.Source} {a : Attempt} {act}
    (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (member : act ∈ modes)
    (ready : t.equipment host (Production.Scope.profile host (input (files "false") act).command)) :
    Reviewed.Denial t a (ask (files "false") act) [problem] :=
  atDemand reached correct platform fair member ready

end Cases
end Production.Standard.Packages.Replay
