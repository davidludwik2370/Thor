import VtGuarantee
import VtCases
import FnReader
import FnJoinChecks

namespace Practical.Verdicts.CallChecks
open PartC Production Production.Standard Flow Vetting
set_option autoImplicit false

open Cases Practical.CheckedFn Practical.Cleanup.Program Composition
set_option maxRecDepth 14000
set_option maxHeartbeats 2400000

-- All command lines, all byte streams, arbitrary calls to the reader.
-- The same allocation flows through a loop then a caller-owned release.
inductive Frame where
  | begin | dispatch | reader (n : Nat) | cleanup | finalState
def base (b : ThorInput.Bytes) : Heap := ⟨⟨[],[],[],[],[],b⟩,1⟩
def owned (b) := (claim (base b) 3 5 value).2
def closed (b) := retire (owned b) root.base
def view : Handle := ⟨left,3,some 5⟩
def useSite := source (.local 0)
def execute (again : Bool) : Machine where
  Control := Frame
  pointerBytes := 8
  positive := by decide
  start := fun _ => some .begin
  next pc choice := match pc with
    | .begin => .allocate (site 1) 3 5 value (fun _ => .dispatch)
    | .dispatch => .indirect (site 6) (some useSite) (.reader 0)
    | .reader n =>
      if choice == 0 then .load useSite left 0 1 "bytes" (fun _ => .reader (n+1))
      else .advance (some (site 2)) none .cleanup
    | .cleanup => .release (site 3) root .finalState
    | .finalState => if again then .load (site 4) left 0 1 "bytes" (fun _ => .finalState)
      else .stop (.returned [])

def expected (b : ThorInput.Bytes) : Frame → Heap
  | .begin => base b
  | .dispatch | .reader _ | .cleanup => owned b
  | .finalState => closed b

def invariant (q : Config (execute false)) :=
  decide (q.1 = expected q.1.shared.external q.2)

theorem callback {q} (seen : Whole.Visit JoinChecks.good Practical.Calls.Example.args q) :
    ProbeValid Practical.Cleanup.Program.machine q := .invocation JoinChecks.accepts seen

theorem inspected (b n) : ProbeValid Reader.loop (owned b, (view,n)) := by
  have objects : Fresh (owned b) := by
    intro item inside
    simp [owned,claim,base] at inside
    subst item
    exact Nat.lt_succ_self 1
  have tickets : Reader.prior (owned b) (owned b).shared.owners := by
    intro item inside
    simp [owned,claim,base] at inside
    subst item
    exact Nat.lt_succ_self 1
  have allowed : Reader.admissible (owned b) view := ⟨rfl,rfl,value,rfl,by decide⟩
  exact .body (s := Reader.reader (owned b)) (i := (view,n)) (Reader.universal objects tickets allowed) allowed .first

theorem positioned (b : ThorInput.Bytes) (pc : Frame) :
    invariant (expected b pc,pc) := by
  apply decide_eq_true
  cases pc <;> rfl

def observed (b : ThorInput.Bytes) (n : Nat) : Move Reader.loop :=
  ⟨some useSite,some (.read left 0 1),none,owned b,(view,n+1)⟩

theorem row (b : ThorInput.Bytes) (pc : Frame) (i : Nat) :
    Justified (m := execute false) (expected b pc,pc) invariant
      (Path.action (m := execute false) (expected b pc,pc) i) := by
  cases pc with
  | begin => exact .plain .statement {} (positioned b .dispatch)
  | dispatch => exact .plain .statement {} (positioned b (.reader 0))
  | reader n =>
    cases i with
    | zero =>
      exact .checked (here := ((owned b,(view,n)) : Config Reader.loop))
        (other := observed b n) rfl ⟨rfl,rfl,rfl,rfl⟩ ⟨0,rfl⟩ (inspected b n) (positioned b (.reader (n+1)))
    | succ => exact .plain .statement {} (positioned b .cleanup)
  | cleanup => exact .plain .relative notes (positioned b .finalState)
  | finalState => exact .stop (.done [])

def proof : Certificate (execute false) where
  first := Cases.main
  admitted := rfl
  covered := invariant
  initial := by
    rintro q ⟨_,b,_,start⟩
    cases start
    exact positioned b .begin
  rows := by
    rintro ⟨h,pc⟩ here i
    have eq : h = expected h.shared.external pc := of_decide_eq_true here
    exact (congrArg (fun k => Justified (m := execute false) (k,pc) invariant
      (Path.action (m := execute false) (k,pc) i)) eq).mpr (row _ pc i)

def route : Alternative.Review (execute false) :=
  ⟨⟨⟨fun _ => true,by
    intro pc i
    change Frame at pc
    cases pc <;> cases i <;> first | exact .inl rfl | exact .inr ⟨rfl,rfl⟩⟩,
      none,0,[]⟩,.composed proof⟩

theorem unbounded :
    (Alternative.output route).answer = .invariant ∧ Safe (memory (execute false)) :=
  ⟨rfl,Composition.safe proof⟩

theorem cannotIgnoreCaller :
    ¬Safe (memory (execute true)) := by
  have bad : Path.witness (execute true) ⟨Cases.main,[0,0,0,1,0],0⟩
      [site 1,site 6,useSite,site 2,site 3,site 4] := by decide +kernel
  exact fun yes => incompatible yes (Path.failure.mpr ⟨_,bad⟩)

end Practical.Verdicts.CallChecks
