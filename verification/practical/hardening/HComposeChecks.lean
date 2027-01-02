import HCompose
import HSelectionChecks

namespace Practical.Hardening.ComposeChecks
open Practical.Hardening Practical.Hardening.CallFrame Practical.Hardening.Compose
open Practical.Hardening.Controls (initial)
open Practical.Hardening.Control (Code)
open Practical.Hardening.SelectionChecks (site generic int put change)
set_option autoImplicit false

def triple := [true,false,true]

def produce (i : Nat) : Code :=
  .seq (.act (.use (.inspect i))) (.seq (.act (.create 4))
    (.seq (.act (.create 5)) (.jump (.ret [some 4,none,some 5]))))

def relay (route : Nat) (swap : Bool) : Frame :=
  let order := fun i => if swap then 1-i else i
  match route with
  | 1 => ⟨[],order,triple,[],[some 2,none,some 0],triple⟩
  | 2 => ⟨[],order,triple,[.copy 6 0],[some 6,none,some 2],triple⟩
  | 3 => ⟨[],order,triple,[.copy 6 2,.copy 7 0],[some 6,none,some 7],triple⟩
  | 4 => ⟨[],order,triple,[.drop 2],[some 0,none],[true,false]⟩
  | 5 => ⟨[],order,triple,[.drop 0],[some 2,none],[true,false]⟩
  | _ => ⟨[],order,triple,[],[some 0,none,some 2],triple⟩

def caller (route : Nat) (swap : Bool) (fault : Nat) : Frame :=
  let two := route < 4
  let order := fun i => 4 + (if swap then 1-i else i)
  let before : List Execution.Op := [.create 4,.create 5] ++
    (if fault = 1 then [.use (.drop 4)] else if fault = 2 then [.use (.drop 5)] else [])
  let after : List Storage.Action := (if fault = 3 then [Storage.Action.drop 0] else []) ++
    [.inspect 0] ++ (if two then [.inspect 2,.drop 2] else []) ++
    (if fault ≥ 3 then [] else [.drop 0]) ++
    (if fault = 2 then [] else [.drop 5]) ++ (if fault = 1 then [] else [.drop 4])
  ⟨before,order,if two then triple else [true,false],after,[none],[false]⟩

def single := site (.known (generic 0)) .unknown int (put 0)
def either := site (.known (generic 0)) (.known (generic 1)) int change

def chainAt (route : Nat) (a b : Bool) (i fault : Nat) : Program :=
  ⟨[caller route b fault,relay route a],single,triple,fun _ => some (produce i)⟩

def score (p : Program) := check p initial 32
def exampleCall := chainAt 0 false false 0 0
def relayWith (f : Frame) := score { exampleCall with callers := [caller 0 false 0,f] }
def rootWith (f : Frame) := score { exampleCall with callers := [f,relay 0 false] }
def plain := relay 0 false
def root := caller 0 false 0

theorem nested : score exampleCall = true := by decide +kernel
theorem oneSwap : score (chainAt 1 true false 0 2) = false := by decide +kernel
theorem twoSwaps : score (chainAt 1 true true 0 2) = true := by decide +kernel
theorem named : score (chainAt 3 true false 1 1) = false := by decide +kernel
theorem alias : score (chainAt 2 false false 0 0) = true := by decide +kernel
theorem dropOther : score (chainAt 4 true true 1 1) = true := by decide +kernel
theorem wrongLayout : relayWith {plain with expects := [true,true,false]} = false := by decide +kernel
theorem missingSlot : relayWith {plain with expects := [true,false]} = false := by decide +kernel
theorem scalarHole : rootWith {root with expects := [true,true]} = false := by decide +kernel
theorem reused : relayWith {plain with output := [some 0,none,some 0]} = false := by decide +kernel
theorem returnedDead : relayWith {plain with after := [.drop 2]} = false := by decide +kernel
theorem lost : relayWith {plain with after := [.copy 0 2]} = false := by decide +kernel
theorem leak : score (chainAt 5 false false 0 4) = false := by decide +kernel
theorem expired : score (chainAt 4 false false 0 3) = false := by decide +kernel
theorem duplicateDrop : rootWith {root with after := .drop 0 :: root.after} = false := by decide +kernel
theorem priorCell : relayWith {plain with after := [.copy 6 0,.drop 0,.inspect 6]} = false := by decide +kernel
theorem replacement : relayWith {plain with after := [.grow 0 true]} = true := by decide +kernel
theorem staleAfterMove : relayWith {plain with after := [.copy 6 0,.grow 0 true,.inspect 6]} = false :=
  by decide +kernel
theorem oldBorrow : relayWith {plain with before := [.use (.drop 1)]} = false := by decide +kernel
theorem aliasArgs : rootWith {root with actual := fun _ => 4} = true := by decide +kernel
theorem passBorrow : relayWith {plain with before := [.use (.copy 6 0)],after := [.drop 0], output := [some 6,none,some 2]} = false := by decide +kernel
theorem longChain : score {exampleCall with callers := root :: List.replicate 6 plain} = true :=
  by decide +kernel

def twoReaders (fault : Nat) : Program :=
  {chainAt 0 false false 0 fault with target := either,body := fun k => some (produce k.1)}

theorem both : score (twoReaders 0) = true := by decide +kernel
theorem secondRequired : score (twoReaders 2) = false := by decide +kernel
theorem absent : score {twoReaders 0 with body := fun k => if k.1 = 1 then none else some (produce 0)}
    = false := by decide +kernel
theorem tooShort : check exampleCall initial 1 = false := by decide +kernel
theorem stopped : score {chainAt 0 false false 0 2 with body := fun _ => some (.choose (.input 0 true) (produce 0) (.jump .stop))} = true := by decide +kernel
theorem badStop : score {chainAt 0 false false 0 2 with body := fun _ => some (.choose (.input 0 true) (produce 0) (.seq (.act (.use (.inspect 1))) (.jump .stop)))} = false :=
  by decide +kernel
theorem badReturn : score {exampleCall with body := fun _ => some (.choose (.input 0 true) (produce 0) (.jump (.ret [some 0,none,some 1])))} = false :=
  by decide +kernel

-- Lookup must use the signature at this call. A proof for the same
-- declaration at a different type is insufficient.
def specialized (p : Program) (actual proved : Specialize.Ty) : Program :=
  {p with target := site (.known (generic 0)) .unknown actual (put 0),
          body := fun k => if k = (0,[proved]) then p.body k else none}

theorem narrowCall : score (specialized exampleCall SelectionChecks.narrow SelectionChecks.narrow) = true :=
  by decide +kernel
theorem wrongInstance : score (specialized exampleCall SelectionChecks.narrow int) = false :=
  by decide +kernel

-- Report the actual owner seen by the callee and the relay's outgoing
-- generations in result order, as well as the final accept/reject bit.
def row (n : Nat) : String :=
  let i := n / 10 % 2
  let route := n / 80
  let ty := if n / 5 % 2 = 0 then int else SelectionChecks.narrow
  let p := specialized (chainAt route (n / 40 % 2 == 1) (n / 20 % 2 == 1) i (n % 5)) ty ty
  let t := descend p.callers initial
  let observations := do
    let [top,f] := p.callers | none
    let some [key] := Selection.collect p.target 32 | none
    let r ← (library p initial).body key
    let paths ← Route.derive 32 r
    let [path] := paths.normal | none
    let sent := finish f (enter top initial) (returned t path)
    some (Summary.owners sent.values)
  match observations with
  | some forwarded => s!"{t.slot i} {forwarded} {(score p).toNat}"
  | none => "missing"

end Practical.Hardening.ComposeChecks
