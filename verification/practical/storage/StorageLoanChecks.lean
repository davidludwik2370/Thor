import StorageDemands
import StorageRights
import StorageResizeChecks

namespace Practical.Storage.LoanChecks
open PartC Production.Standard.General.Lifetime
open Production hiding Route
open Production.Standard.General hiding origin
open Production.Standard.Flow
open Practical.Storage.Checks Call
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def home (i : Nat) := slot (site,[]) false i
def sibling := {row with localSlot := home 2}
def sub := (row.borrow (home 3) [] 0 1 false).getD row
def nested := (sub.borrow (home 4) [] 0 1 false).getD row
def x : Agreement.Argument := ⟨⟨"a",site,.flat⟩,row,[],[],[]⟩
def y : Agreement.Argument := ⟨⟨"b",site,.rows⟩,listRef,[],[],[]⟩
def op (a : AccessPath) : History.Row :=
  ⟨some site,outer.2,some (.read a.allocation 0 1),outer.2,[a]⟩
def otherWrite := {op sibling with op := some (.write sibling.allocation 0 1)}
def f : Agreement.Frame := ⟨outer.2,outer.2,[otherWrite],[],none,[x,y],[]⟩

theorem collisions :
    isolated [x,y] x ∧ ¬isolated [x,x] x ∧ ¬isolated [x,{y with rows := [nested]}] x ∧
    ¬isolated [x,{y with contents := [sub.allocation]}] x ∧
    ¬isolated [y] {y with rows := [row,sibling]} := by decide +kernel

theorem paths :
    checkInputs f x false ∧ ¬checkInputs f {x with path := sibling} false ∧
    checkInputs f {x with path := sibling} true ∧
    ¬checkInputs f {x with rows := [nested]} true ∧
    ¬checkInputs {f with body := [{otherWrite with routes := []}]} x false := by decide +kernel

theorem future :
    durationOK row sub true [op nested,op sibling] ∧
    ¬durationOK row sub true [op sibling,op nested] ∧
    durationOK row sub false [op sibling,op nested] ∧
    ¬durationOK row sub false [{op row with op := some (.release row.allocation)},op nested] ∧
    ¬durationOK row sub true [{op sibling with routes := []},op nested] := by decide +kernel

def engine : Machine :=
  ⟨Unit,8,by decide,fun _ => some (),fun _ _ => .transfer site payload.1 (fun _ => ())⟩
def resolve : History.Resolve engine := fun _ _ => [row]
def src : Config engine := (outer.2,())
def dst : Config engine := (reissue outer.2 payload.1.base 7,())
def send : Move engine := ⟨some site,some (.transfer payload.1),none,dst⟩

theorem traced : History.Segment resolve src [History.row resolve src send] dst := by
  refine .more ⟨0,rfl⟩ ?_ (.done _)
  intro a used
  cases used
  exact endableIff.mp (by decide +kernel)

theorem copied_after_move :
    ¬Call.named {op nested with before := dst.1} ∧
    Call.named (op nested) ∧
    (selected dst.1 nested).life (idOf nested) = .dead ∧
    (selected dst.1 listRef).life (idOf listRef) = .live := by decide +kernel

theorem lost_destination : ¬row.write (fun _ => none) dst.1 0 1 := by
  have fresh : Fresh src.1 := by
    intro p mem
    change p ∈ [_,_] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl <;> decide +kernel
  have entry : active src.1 row := History.SourcePlace.Calls.Replay.Loans.live.mp (by decide +kernel)
  have check := Trace.destination (i := 0) (n := 1) traced fresh entry (fun _ => none)
    (by decide +kernel)
  intro ok
  exact (check.mp ok).1 _ (List.mem_singleton_self _)
    ⟨payload.1,⟨rfl,rfl⟩,Or.inr (Or.inl rfl)⟩

theorem role_change :
    ¬row.release dst.1 ∧ listRef.release dst.1 ∧
    ¬Vetting.legal dst.1 (.transfer payload.1) := by
  have fresh : Fresh src.1 := by simp [Fresh,src,outer,payload,start,claim]
  have sent := Trace.title_rights traced fresh
    (w := payload.1) (by decide +kernel) binder []
  have other := Trace.title_rights traced fresh
    (w := outer.1) (by decide +kernel) binder []
  have lost : ¬History.preserved payload.1.base [History.row resolve src send] :=
    fun kept => kept _ (List.mem_singleton_self _) ⟨payload.1,⟨rfl,rfl⟩,Or.inr (Or.inl rfl)⟩
  have stay : History.preserved outer.1.base [History.row resolve src send] := by
    simp [History.preserved,History.ends,History.row,send,sameAllocation,outer,claim,payload]
    rintro x eq _ rfl
    contradiction
  exact ⟨fun owns => lost (sent.2.2.1.mp owns),other.2.2.1.mpr stay,
    fun owns => lost (sent.2.2.2.mp owns)⟩

def pin : Heap := {outer.2 with shared := {outer.2.shared with pins := [(payload.1.base,0)]}}

theorem no_end :
    (readable pin payload.1 0 1).isSome ∧ ¬endable pin payload.1 ∧ endable pin outer.1 ∧
    ¬endable outer.2 {payload.1 with size := 1} ∧ ¬endable outer.2 nested.allocation ∧
    ¬endable outer.2 {payload.1 with owner := some 42} := by decide +kernel

def flag (yes : Bool) : Agreement.Outcome := ⟨site,1,home 5,"ok",0,yes⟩
def offer (yes : Bool) : Agreement.Frame :=
  if yes then {f with
    after := dst.1, body := [History.row resolve src send], flag := some (flag yes),
    outputs := [(x.component,title binder [] (successor payload.1 7))]}
  else {f with body := [], flag := some (flag yes)}

theorem guarded_edges (yes : Bool) :
    Agreement.take (offer yes) row none (Agreement.matchesGuard (offer yes).flag
      (some ⟨"ok",true⟩)) := by
  have start : active (offer yes).before row := by
    cases yes <;> exact History.SourcePlace.Calls.Replay.Loans.live.mp (by decide +kernel)
  have own : endable (offer yes).before row.allocation := by cases yes <;> decide +kernel
  apply And.left (b := _)
  apply Call.guarded start own (t := 7) rfl
  · intro pos
    cases yes
    · simp [Agreement.matchesGuard,offer,flag] at pos
    · exact ⟨rfl,⟨_,List.mem_singleton_self _,rfl⟩,_,List.mem_singleton_self _,rfl⟩
  · intro neg
    cases yes
    · exact ⟨rfl,rfl⟩
    · exact (neg ⟨flag true,rfl,rfl,rfl⟩).elim

-- A retained sibling cannot cover a moved input at a shared return.
-- No fit or lifetime fact about the final heap is given to at_join.
theorem joined_loss (split) :
    ¬permitsBranch [observe src.1 row,observe dst.1 listRef,observe dst.1 row]
      (observe dst.1 row).key split := by
  let body := [History.row resolve src send]
  let paths := [(observe src.1 row,[]),(observe dst.1 listRef,body),(observe dst.1 row,body)]
  have fresh : Fresh src.1 := by simp [Fresh,src,outer,payload,start,claim]
  have covered : ∀ p ∈ paths, p.1.key = (observe dst.1 row).key → Trace.Reached p.1 p.2 := by
    intro p mem _
    simp only [paths,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact ⟨engine,resolve,src,src,.done _,fresh,
        History.SourcePlace.Calls.Replay.Loans.live.mp (by decide +kernel),rfl⟩
    all_goals exact ⟨engine,resolve,src,dst,traced,fresh,
      History.SourcePlace.Calls.Replay.Loans.live.mp (by decide +kernel),rfl⟩
  intro granted
  have safe := ((Trace.at_join paths _ split covered).mp granted).2
    (observe dst.1 row,body) (by simp [paths]) rfl
  exact safe _ (List.mem_singleton_self _) ⟨payload.1,⟨rfl,rfl⟩,Or.inr (Or.inl rfl)⟩

def demand (arg : Agreement.Argument) (kind : Standard.Contracts.Kind) : Standard.Contracts.Demand :=
  ⟨arg.component,⟨kind,[arg.component.name],none,site⟩,none⟩

theorem matching :
    coversInputs {f with body := [op nested]} [demand x .exclusive,demand y .write] ∧
    ¬coversInputs f [demand x .exclusive,demand y .write] ∧
    ¬coversInputs f [demand x .read] ∧
    ¬coversInputs {f with inputs := [x]} [demand x .read,demand y .write] ∧
    ¬coversInputs {f with inputs := [x,x]} [demand x .read] ∧
    ¬coversInputs {f with before := pin,body := []} [demand x .exclusive,demand y .read] ∧
    ¬coversInputs f [demand x .take,demand y .write] := by decide +kernel

end Practical.Storage.LoanChecks
