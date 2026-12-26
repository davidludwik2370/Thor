import ThorHelpers
import ThorCollections
import ThorForeign
import ThorWorkers
import ThorInterfaces

section
open ThorAccounting ThorInterfaces
def parts : Ledger :=
  [⟨.inherited,"import",["import","lib"]⟩,⟨.trusted,"cleanup",["defer","release"]⟩,
   ⟨.trusted,"cleanup",["defer","release"]⟩]
def singleUse : Use := ("cleanup",["defer","release"])
example : uses parts = [("",["import","lib"]),singleUse,singleUse] := by decide +kernel
example : uses parts ≠ [("",["import","lib"]),singleUse] := by decide +kernel
example : uses parts ≠ [singleUse,singleUse,("",["import","lib"])] := by decide +kernel
example : uses parts ≠ [("",["import","lib"]),singleUse,("cleanup",["release"])] := by decide +kernel
end

section
open ThorHelpers
example : bound 0 0 true = some 0 ∧ bound 0 0 false = none := by decide +kernel
example : bound 8 (-8) false = some 0 ∧ bound 8 (-9) true = none := by decide +kernel
example : bound 8 8 false = none ∧ bound 8 8 true = some 8 := by decide +kernel
example : bound 1 (-(2^127)) false = none ∧ bound 3 (2^128-1) false = none := by decide +kernel
example : fits 256 255 ∧ ¬ fits 257 255 ∧ fits 0 0 := by decide +kernel
example : finish 1 (some ⟨0,none⟩) [none] = [] := by decide +kernel
example : finish 1 (some ⟨0,none⟩) [some ⟨2,none⟩] = [(2,1)] := by decide +kernel
example : finish 1 none [some ⟨3,some 5⟩] ≠ [(3,1)] := by decide +kernel
example : appendChunks id [] [[1,2],[],[3]] ≠ [3,1,2] := by decide +kernel
def scratch : ThorContracts.Scratch :=
  ⟨[1,2],[2],[(2,true)],.node [5] .nil .nil⟩
example : scratch.checkExit := by decide +kernel
example : ¬ ({scratch with named := [1,2]}).checkExit := by decide +kernel
example : ¬ ({scratch with outgoing := [(1,false)]}).checkExit := by decide +kernel
example := isolated scratch (by decide +kernel) (fun _ => true) 3
  (by simp [scratch])
end

section
open ThorCollections
example : mapped (· * 2) [1,3,2] = [2,6,4] := by decide +kernel
example : reduce (fun a x => a * 10 + x) 0 [3,2,1] = 321 := by decide +kernel
example : stop true [] ∧ ¬stop false [] ∧ stop false [false,true,false] := by decide +kernel
example : orderedCopy (· < ·) [2,1,2] [1,2,2] := by decide +kernel
example : ¬orderedCopy (· < ·) [2,1,2] [1,1,2] := by decide +kernel
example : ¬orderedCopy (· < ·) [2,1] [2,1] := by decide +kernel
example : row [1,2] [3] 1 = none ∧ row [1,2] [3] 0 = some (1,3) := by decide +kernel
def cycle : Edges := fun r _ => if r.1 = 1 then some (2,7) else some (1,0)
example : follow (cloned 4 cycle) (5,0) [0,1,2] = some (6,7) := by decide +kernel
example : follow (cloned 4 cycle) (5,0) [0,1] ≠ some (1,0) := by decide +kernel
example : destroy 1 [(1,0),(2,1),(1,2)] = [(2,1)] := by decide +kernel
example : ¬ parsed (fun _ => (0,false)) "overflow" 0 true := by decide +kernel
end

section
open ThorForeign
def args : List Arg := [⟨0,.owner 1⟩,⟨1,.viewOf 2⟩]
example : accepts [1,2] [.consume,.borrow] args args := by decide +kernel
example : ¬accepts [1,2] [.consume,.borrow] args args.reverse := by decide +kernel
example : ¬accepts [1] [.consume,.borrow] args args := by decide +kernel
example : ¬accepts [1,2] [.consume] args args := by decide +kernel
example : ¬accepts [1,2] [.consume,.consume] args args := by decide +kernel
example : ¬accepts [1,2] [.consume,.borrow] (args ++ args) (args ++ args) := by decide +kernel
def shared : List Arg := [⟨0,.owner 1⟩,⟨1,.viewOf 1⟩]
example : ¬accepts [1] [.consume,.borrow] shared shared := by decide +kernel
example : accepts [1] [.borrow,.borrow] shared shared := by decide +kernel
example : remaining [1,2] [.consume,.borrow] args = [2] := by decide +kernel
example : ¬valid [1] .retainStatic (.owner 1) := by decide +kernel
example : run .cold [.init,.guardReady,.beginFrame,.text,.endFrame,.close] = some .closed := by decide +kernel
example : run .cold [.init,.beginFrame,.endFrame,.close] = none := by decide +kernel
example : run .cold [.init,.guardReady,.beginFrame,.close] = none := by decide +kernel
example : run .cold [.init,.guardReady,.text,.close] = none := by decide +kernel
end

section
open ThorWorkers ThorParallel
example : workers 0 (-1) 4 true false true = none := by decide +kernel
example : workers 6 4 8 true false false = some 1 := by decide +kernel
example : workers 6 4 8 true true true = some 1 := by decide +kernel
example : history true (fun i => i != 2) 2 = [.run,.retire] := by decide +kernel
example : history false (fun _ => true) 1 = [.run,.retire] := by decide +kernel
example : history true (fun _ => true) 1 ≠ [.start,.run,.destroy,.retire] := by decide +kernel
example : history true (fun _ => true) 1 ≠ [.start,.run,.retire,.join,.destroy] := by decide +kernel
example : history true (fun _ => false) 2 ≠ [.run,.run,.retire] := by decide +kernel
example : ¬admit ⟨[1,2],2,true,false⟩ ∧ ¬admit ⟨[],3,true,true⟩ ∧
    ¬admit ⟨[],3,false,false⟩ := by decide +kernel
example : place (· * 2) [2,0,1] 1 = some 2 ∧ place (· * 2) [0,2] 1 = none := by decide +kernel
example : ¬List.Perm [1,1,2] (List.range 3) := by decide +kernel
end
