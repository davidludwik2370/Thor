import MsAssurance
import MsDepthChecks
import MsFragmentChecks

namespace Practical.Memory.LowerChecks
open PartC Production Production.Standard Flow Vetting
open Production.Standard.General hiding origin
open History Safety Practical.Cleanup Program
set_option autoImplicit false

open Cases
set_option maxRecDepth 16000
set_option maxHeartbeats 4200000

theorem recursive {q} (seen : Chain.Seen StackChecks.program (StackChecks.initial 1) q) :
    ∀ n e, Target.step q n = .inr e → passes q.1 e.access := by
  have ok := StackChecks.arbitraryDepth (Chain.attempts.mp seen)
  intro n e hit
  exact passesIff.mpr (ok.2.1 e ⟨n,(Target.one q n).symm.trans hit⟩).1

theorem delivery {xs out} (done : Chain.Run StackChecks.program (StackChecks.initial 1) xs out) :
    out = StackChecks.reply ∧ Functions.ReturnFrame empty (Publication.deliver out) :=
  StackChecks.forwarded (Chain.results.mp done)

-- Exhibit an actual lowered call through any finite nesting depth. Its
-- returned storage supplies a serializable image, without postulating
-- either a successful run or the existence of reconstruction evidence.
theorem throughReplay (route : List Nat) (valid : ∀ k ∈ route, k = 1 ∨ k = 2)
    (h : Heap) (fresh : Fresh h) (slot : Nat → Nat) :
    ∃ xs cs k m v,
      DepthChecks.Chain route (StackChecks.initial 1) ∧
      Chain.Run StackChecks.program (StackChecks.initial 1) xs StackChecks.reply ∧
      Staging.Publication.Serial.cells StackChecks.reply.caller (Publication.deliver StackChecks.reply).owners = some cs ∧
      Staged.restore h slot ⟨value (.allocation (issued StackChecks.owned.1 2)),cs⟩ = some (k,v) ∧
      Staging.Publication.Materialized StackChecks.owned.2 h k
        ⟨value (.allocation (issued StackChecks.owned.1 2)),cs⟩ m v := by
  have path := DepthChecks.anyDepth route valid 1
  obtain ⟨xs,sent⟩ := DepthChecks.terminates path
  have paid := (Stack.summary StackChecks.closure sent (by decide +kernel)).2
  obtain ⟨_,_,out⟩ := Staged.packed paid
    (root := value (.allocation (issued StackChecks.owned.1 2))) rfl
  obtain ⟨_,_,_,_,got,ran,materialized⟩ := Staged.build out slot fresh
  exact ⟨_,_,_,_,_,path,Chain.results.mpr sent,got,ran,materialized⟩

open Practical.Calls
def nested : Targets.Expr Nat :=
  .bind (.choose (.literal (some 17)) (.literal (some 29))) (.bind (.slot 0) (.slot 1))

theorem captured (n : Option Nat) :
    Dispatch.run (Dispatch.emit nested) ([some 31],some 43) ([some 31],n) ↔
      n = some 17 ∨ n = some 29 := by
  rw [Dispatch.exactTargets]
  simp only [nested,true_and]
  constructor
  · intro h
    cases h with
    | save one two =>
      cases two with
      | save _ last =>
        cases last with
        | read found =>
          cases found
          cases one with
          | left h => cases h; exact .inl rfl
          | right h => cases h; exact .inr rfl
  · rintro (rfl|rfl)
    · exact .save (.left .value) (.save (.read rfl) (.read rfl))
    · exact .save (.right .value) (.save (.read rfl) (.read rfl))

def raw : Value := ⟨"bytes",[1,2,3,4],[(1,⟨9,8,1⟩)]⟩
def block := Buffers.issue empty 6 42 raw
def clone := Buffers.clone 2 block.2 block.1 1 3 6 "bytes"
def grew := Relocation.grow block.2 (some block.1) raw 7 (some 6)
def issuedAgain := Buffers.handoff block.2 block.1

-- loweredCopy
#guard clone.any (fun (w,k) => w.base == ⟨6,2,0⟩ && w.size == 3 &&
    k.shared.objects.lookup w.base == some ⟨"bytes",[2,3,4],[(0,⟨9,8,1⟩)]⟩ &&
    k.shared.objects.lookup block.1.base == some raw) &&
  (Buffers.copy 3 block.2 block.1 2 2 "bytes").any (·.references.isEmpty) &&
  (Buffers.clone 2 block.2 block.1 2 3 7 "bytes").isNone &&
  (Relocation.view block.1 1 3 false).any (fun w => w.owner.isNone && w.base.offset == 1) &&
  (Relocation.view block.1 5 0 false).isNone

-- loweredGrowth
#guard grew.1 && grew.2.2.2.bits == [1,2,3,4,0,0,0] &&
  grew.2.2.2.references == raw.references && !endable grew.2.1 block.1 &&
  grew.2.2.1.any (fun w => w.base == ⟨6,2,0⟩ && endable grew.2.1 w) &&
  (Relocation.grow block.2 (some block.1) raw 7 none) == (false,block.2,some block.1,raw) &&
  (Relocation.grow block.2 (some block.1) raw 4 (some 6)) == (true,block.2,some block.1,raw) &&
  !endable issuedAgain.2 block.1 && endable issuedAgain.2 issuedAgain.1 &&
  block.1.base == issuedAgain.1.base

def ptr : Ref := ⟨4,14,0⟩
def top : Value := ⟨"top",List.replicate 16 0,[(0,ptr),(8,ptr)]⟩
def image : Staging.Image := ⟨top,[(ptr,payload 3)]⟩
def staged := Staged.restore empty (fun _ => 4) image

-- loweredReplay
#guard staged.any (fun (k,x) =>
    x.references == [(0,⟨4,1,0⟩),(8,⟨4,1,0⟩)] &&
    (Staged.restore k (fun _ => 4) image).any (fun (h,y) =>
      y.references == [(0,⟨4,2,0⟩),(8,⟨4,2,0⟩)] &&
      h.shared.objects.lookup ⟨4,1,0⟩ == some (payload 3))) &&
  (Staged.restore empty (fun _ => 4) ⟨top,[]⟩).isNone &&
  (Staged.restore empty (fun _ => 4) ⟨top,[(ptr,raw)]⟩).isNone

def observe : Nat → Stack.Point → String
  | 0,_ => "gap"
  | fuel+1,q =>
    match Target.step q 0 with
    | .inl (.returned [x]) =>
      match x.references with
      | [(0,r)] =>
        if (q.1.shared.objects.lookup r).isSome then toString r.generation else "stale"
      | _ => "gap"
    | .inl _ => "gap"
    | .inr e => if passes q.1 e.access then observe fuel e.after else "fault"

-- These probes distinguish which address survives. Some deliberately
-- violate cleanup, so the raw machine observes the first failing read or
-- a stale returned address without ever executing invalid native code.
def result (mask : Nat) :=
  let pick := mask.testBit 0
  let assign := bind dest (if pick then second else first)
  let save := Order.Code.action (Action.output [.place dest] (mask.testBit 1))
  let rebind := Order.Code.register (Action.bind [some dest] [if pick then first else second])
  let ops := (if mask.testBit 2 then [rebind] else []) ++
    (if mask.testBit 3 then [later (if pick then second else first)] else []) ++
    (if mask.testBit 4 then [FragmentChecks.delayed dest] else [])
  let cleanup := if mask.testBit 5 then ops.reverse else ops
  let tail := if mask.testBit 6 then [save,.jump .returning,.trap] else [bind dest first,save]
  observe 96 (beginAt empty {} (seq ([one first,one second,assign] ++ cleanup ++ tail)))

-- exitModes
#guard result 0 == "1" && result 65 == "2" &&
  result 69 == "2" && result 71 == "1" &&
  result 73 == "stale" && result 121 == "fault"

end Practical.Memory.LowerChecks
