import P3GeneralControlCases

namespace Production.Standard.General.Control.Cases
open PartC Flow Vetting
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def ok (body : Code) (xs : List W) (outcome : Stop := .returned []) :=
  Flow.finish 220 (root false body) == some (Flow.Answer.mk (trace xs) outcome Literal.initial)

-- The first execution happens to return normally. The alternative is
-- still reachable, so this cannot be used as a proof of memory safety.
def alternative : Code := .action (.indirect (site 77) none skip)
def paths : Code := .choose (fun n => if n == 0 then skip else alternative)

theorem alternatives : ok paths [] ∧ ¬linear (project false paths) 160 (root false paths) := by
  decide +kernel

theorem otherPath : Failure (memory (project false paths).machine) [site 77] := by
  let m := (project false paths).machine
  let q : Config m := root false paths
  let r : Config m := (q.1,State.mk alternative [] 0)
  let endState : Config m := (q.1,State.mk skip [] 0)
  have entered : Vetting.Reach (memory m) q [] := .start ⟨[],[],emptyInput,rfl⟩
  have later : Vetting.Reach (memory m) r [] :=
    .next (site := none) (op := none) entered
      ⟨⟨none,none,none,r⟩,⟨1,rfl⟩,rfl,rfl,rfl⟩ (by intro a h; contradiction)
  exact ⟨r,[],site 77,.indirect none,endState,[],later,
    ⟨⟨site 77,some (.indirect none),none,endState⟩,⟨0,rfl⟩,rfl,rfl,rfl⟩,
    True.intro,by intro h; contradiction,rfl,.slnil⟩

theorem cannotCertify : ¬Safe (memory (project false paths).machine) :=
  fun safe => incompatible safe otherPath

def indirectTest (guarded : Bool) : Code :=
  indirect guarded (fun _ => none) (mark 2) (site 3) [mark 4,mark 5]

theorem callback :
    ok (indirectTest true) [2,4,5] (.trapped (site 3) "Cannot call a nil fn callback") ∧
    Flow.violation 80 (root false (indirectTest false)) [] =
      some [site 20,site 20,site 20,site 3] := by decide +kernel

def writePair (target value : W) := emit (target*10+value)
def writeBoth : Code := assign writePair [mark 1,mark 2] [mark 3,mark 4]
def interrupted : Code := assign writePair
  [mark 1,sequence (emit 2) (.finish (.ret (site 70) []))] [mark 3,mark 4]

theorem destinations :
    ok writeBoth [1,2,3,4,13,24] ∧ ¬ok writeBoth [1,3,13,2,4,24] ∧
    ok interrupted [1,2] ∧
    ok (.ensure interrupted (fun _ => emit 8)) [1,2,8] ∧
    ok (.ensure (trap (site 5) "stopped") (fun _ => emit 8)) []
      (.trapped (site 5) "stopped") := by decide +kernel

def cycleExit : Code :=
  .loop (site 5) (.ensure
    (.loop (site 7) (.ensure (.finish (.leave (site 9) (site 5))) (fun _ => emit 2)) (emit 20))
    (fun _ => emit 3)) (emit 30)

theorem nesting :
    ok cycleExit [2,3] ∧ ¬ok cycleExit [3,2] ∧
    (Flow.finish 16 (root false (.loop (site 5) skip skip))).isNone ∧
    ok main [20,1,11,3,21,103,3,8,108,8] ∧ ¬ok main [20,1,11,3,21,103,103,8,108,108] := by decide +kernel

end Production.Standard.General.Control.Cases
