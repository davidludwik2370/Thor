import HBridge

namespace Practical.Hardening.Controls
open Practical.Hardening ThorShipReads ThorShipStore
set_option autoImplicit false

def initial : Storage.State := ⟨2, fun i => i%2, fun k => k < 2⟩
def left := Storage.step initial (.drop 1)
def right := Storage.step (Storage.step initial (.copy 2 1)) (.drop 0)

theorem correlated : Storage.reads [left,right] 2 = true := by decide +kernel
theorem crossed : Storage.reads [left,Storage.step initial (.drop 0)] 2 = false := by decide +kernel
theorem copied : Storage.check [.copy 3 2,.drop 0,.inspect 3] [initial] = false := by decide +kernel
theorem retained : Storage.check [.grow 0 false,.inspect 2] [initial] = true := by decide +kernel
theorem replaced : Storage.check [.grow 0 true,.inspect 2] [initial] = false := by decide +kernel
theorem refreshed : Storage.check [.grow 0 true,.copy 2 0,.inspect 2] [initial] = true := by decide +kernel

def ledger : Summary.Ledger := ⟨initial,id⟩
theorem consumed : (Summary.transfer ledger 0 1 true).heap.live 0 = false := by decide +kernel
theorem refused : (Summary.transfer ledger 0 1 false).heap.live 0 = true := by decide +kernel
theorem sameHeap : (Summary.transfer ledger 0 1 true).backing 2 = 0 := by decide +kernel
def movedOnce := Summary.transfer ledger 0 1 true
theorem cannotMoveTwice : (Summary.attempt movedOnce 2 3 true).isNone = true := by decide +kernel
theorem staleOnRefusal : (Summary.attempt movedOnce 2 3 false).isNone = true := by decide +kernel
theorem forwardAgain : (Summary.attempt movedOnce 1 3 true).isSome = true := by decide +kernel
theorem duplicate : Summary.valid 2 [true,false,true] [some 2,none,some 2] = false := by decide +kernel
theorem borrowed : Summary.valid 2 [true,false,true] [some 1,none,some 2] = false := by decide +kernel
theorem unaccounted : Summary.paid [some 2,none,some 3] [] [3] = false := by decide +kernel
theorem split : Summary.paid [some 2,none,some 3] [3] [2] = true := by decide +kernel

def good : Dispatch.Exit := ⟨1,initial,[],[some 1],[],[1]⟩
def expired := {good with pending := [.drop 1]}
def casesFor (k : Nat) := if k = 0 then some [good] else some [good, expired]
theorem afterCleanup : Dispatch.acceptable [true] expired = false := by decide +kernel
theorem lifo : Dispatch.acceptable [true] {good with pending := [.drop 0,.inspect 2]} = true := by decide +kernel
theorem reversed : Dispatch.acceptable [true] {good with pending := [.inspect 2,.drop 0]} = false := by decide +kernel
theorem saved : Dispatch.verifyCall [some 0] (.bind (.slot 0) (.slot 0)) [true] casesFor = true :=
  by decide +kernel
theorem otherBranch : Dispatch.verifyCall [] (.choose (.literal (some 0)) (.literal (some 1)))
    [true] casesFor = false := by decide +kernel
theorem empty : Dispatch.verifyCall [] (.literal (some 0)) [true] (fun _ : Nat => some []) = false :=
  by decide +kernel
theorem unknown : Dispatch.verifyCall [] .unknown [true] casesFor = false := by decide +kernel
theorem absent : Dispatch.verifyCall [] (.literal none) [true] casesFor = false := by decide +kernel
theorem outside : Dispatch.verifyCall [] (Dispatch.atIndex [some 0] 0 2 0) [true] casesFor = false :=
  by decide +kernel

def cycle (k : Nat) := if k = 0 then [1] else [0]
theorem inactive : Stage.helper [0,1,2] cycle [0] (· != 2) = true := by decide +kernel
theorem indirect : Stage.helper [0,1,2] cycle [0] (· != 1) = false := by decide +kernel
theorem incomplete : Stage.helper [0] cycle [0] (fun _ => true) = false := by decide +kernel
theorem missingRoot : Stage.helper [0] cycle [1] (fun _ => true) = false := by decide +kernel

theorem danglingOutside : Cache.entire ⟨[0,1],fun i => [2*i],[0]⟩ (fun _ => true) = false :=
  by decide +kernel
theorem unseenRoot : Cache.entire ⟨[],fun _ => [],[1]⟩ (fun _ => true) = false := by decide +kernel

def key : Key := (.helper,"a")
def before : World := fun q => if q = .file "." "a" then some (.data [1,2]) else some .missing
def dep : Query := .environment "mode"
def nested : Program Bool := fun _ => ThorShipReads.bind (.ask (.file "." "a") .done)
  (fun _ => .ask dep fun v => .done (v == .missing))
def after : World := fun q => if q = dep then some (.data [3]) else before q
def packet := ThorShipStore.step nested [] (.write 0 key before true)
theorem nestedRead : (probe packet 0 key after).isNone = true := by decide +kernel
theorem lostRead : probe [(0,key,true,[(.file "." "a",.data [1,2])])] 0 key after ≠ run after (nested key) :=
  by decide +kernel
theorem differentLayer : (probe packet 0 (.scope,"a") before).isNone = true := by decide +kernel
theorem incompleteWrite :
    (probe (ThorShipStore.step nested packet (.write 0 key before false)) 0 key before).isNone = true :=
  by decide +kernel

theorem closing : Edit.shift 2 false [(0,0,4),(2,2,8)] = 4 := by decide +kernel
theorem opening : Edit.shift 2 true [(0,0,4),(2,2,8)] = 12 := by decide +kernel
theorem wrongRevision : (Edit.publish before "." "a" [1,0] []).isNone = true := by decide +kernel
theorem overlapping : (Edit.publish before "." "a" [1,2] [(0,2,[]),(1,2,[])]).isNone = true :=
  by decide +kernel

def editedInputs : Cache.Inputs where
  graph := fun _ => .ask (.file "." "a") fun v =>
    .done ⟨[0,1],fun i => if i == 0 && v != .data [1,2] then [1] else [],[0]⟩
  sites := fun _ _ => .ask dep fun mode => .done fun i =>
    ⟨[],.literal (some (if mode == .missing then i else 0)),[true],casesFor⟩

def replay (w : World) (edits : Edit.Batch) :=
  (Edit.publish w "." "a" [1,2] edits).bind fun now =>
    Cache.resume (Cache.program editedInputs) [] [.write 0 key before true,.interrupt,.relocate 1 0]
      1 key now

theorem helperOnly : replay before [] = some (true,false) := by decide +kernel
theorem addedEdge : replay before [(1,2,[3])] = some (false,false) := by decide +kernel
theorem changedTarget : replay after [(1,2,[3])] = some (true,true) := by decide +kernel
theorem failedRead : replay (fun q => if q = dep then none else before q) [] = none :=
  by decide +kernel

end Practical.Hardening.Controls
