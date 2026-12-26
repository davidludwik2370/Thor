import ThorContracts

namespace RegionChecks
open ThorRegions ThorContracts

def heap : Heap := fun i => ⟨2,if i = 0 then .bytes else .table 7 8,8,6,true,true⟩
def key : Ref := ⟨0,2,.bytes,0,6,true⟩
def table : Ref := ⟨1,2,.table 7 8,0,6,true⟩
def row := subview key 1 5 false
def middle := subview row 1 3 true

example : graph heap [key,table,row,middle] := by decide +kernel
example : locate heap middle 0 false = some (0,2) := by decide +kernel
example : locate heap middle 0 true = none := by decide +kernel
example : locate heap middle 2 false = none := by decide +kernel
example : ¬ header heap {key with size := 7} := by decide +kernel
example : ¬ header heap {key with size := 0, base := 7} := by decide +kernel
example : header heap {key with size := 0, base := 6} := by decide +kernel
example : ¬ header heap {key with epoch := 1} := by decide +kernel
example : ¬ header heap {table with kind := .table 8 7} := by decide +kernel
example : ¬ graph (retire heap 0) [table,middle] := by decide +kernel
example : header (retire heap 0) table := by decide +kernel
example : ¬ graph (replace heap 0 (heap 0)) [table,key] := by decide +kernel

def kinds : List Kind := [.keys 2,.table 2 3,.column 0 7,.column 1 7,.limbs,.pointer 3,.scalar 8]
example : kinds.all (fun k =>
    let h := replace heap 0 {heap 0 with kind := k}
    let current := {key with epoch := 3, kind := k}
    header h current && !header h key && !header h {current with kind := .bytes} &&
    !header (retire h 0) current) := by decide +kernel
example : register [some 1,some 7,none,some 9] [] = .failed [7,1] := by decide +kernel
example : register [none,some 1] [9] = .failed [9] := by decide +kernel
example : register [some 1,some 2] [] = .ready [1,2] := by decide +kernel

def mainArg : Input := ⟨key,true,[],[],[]⟩
def put : Permission := .take (some true) (some 9)
def ok : Path := ⟨[(0,true)],none,.store 9⟩
def kept : Path := ⟨[(5,false)],none,.retain⟩
def borrowed : Path := {kept with view := some middle}

example : accepts heap mainArg put true .absent [9] ok := by decide +kernel
example : accepts heap mainArg put false .absent [] kept := by decide +kernel
example : ¬ accepts heap mainArg put true .absent [] ok := by decide +kernel
example : ¬ accepts heap mainArg put true .absent [9] kept := by decide +kernel
example : ¬ accepts heap mainArg put false .absent [9] ok := by decide +kernel
example : ¬ accepts heap mainArg put true .absent [9,8]
    {ok with finish := .store 8} := by decide +kernel
example : ¬ accepts heap {mainArg with owner := false} put true .absent [9] ok := by decide +kernel
example : accepts heap mainArg (.consume (some false)) false .absent []
    {kept with finish := .release} := by decide +kernel
example : ¬ accepts heap mainArg (.consume none) false .absent [] kept := by decide +kernel
example : accepts heap mainArg (.take none none) false .owned []
    {kept with finish := .result} := by decide +kernel
example : ¬ accepts heap mainArg (.take none none) false .absent []
    {kept with finish := .result} := by decide +kernel
example : accepts heap mainArg .read true .borrowed [] borrowed := by decide +kernel
example : ¬ accepts heap mainArg .read true .absent [] borrowed := by decide +kernel
example : ¬ accepts heap mainArg .read true .borrowed []
    {borrowed with view := some table} := by decide +kernel
example : ¬ accepts heap mainArg .read true .borrowed []
    {borrowed with accesses := [(2,true)]} := by decide +kernel
example : ¬ accepts heap mainArg .write true .absent []
    {kept with accesses := [(6,false)]} := by decide +kernel
example : ¬ accepts heap mainArg put true .absent [9] {ok with view := some key} := by decide +kernel
example : permits heap {mainArg with others := [row]} .write := by decide +kernel
example : ¬ permits heap {mainArg with v := subview key 0 1 true, others := [row]}
    .exclusive := by decide +kernel
example : ¬ permits heap {mainArg with loans := [(row,false)]} .write := by decide +kernel
example : permits heap {mainArg with loans := [(row,false)]} .read := by decide +kernel
example : ¬ permits heap {mainArg with loans := [(row,true)]} .read := by decide +kernel

def during (writes joined : Bool) : Input := {mainArg with workers := [⟨42,0,writes,joined⟩]}
example : permits heap (during false false) .read := by decide +kernel
example : ¬ permits heap (during false false) put := by decide +kernel
example : ¬ permits heap (during true false) .read := by decide +kernel
example : permits heap (during true true) put := by decide +kernel

def frame : Scratch := ⟨[1,2,3],[1,3,4],[(1,true),(3,true)],
    .node [1,2] (.node [3] .nil .nil) .nil⟩
example : frame.checkExit := by decide +kernel
example : reclaim frame = [2] := by decide +kernel
example : ¬ Scratch.checkExit {frame with named := [1,2,3]} := by decide +kernel
example : ¬ Scratch.checkExit {frame with live := [1,2]} := by decide +kernel
example : ¬ Scratch.checkExit {frame with outgoing := [(1,true),(3,false)]} := by decide +kernel
example : ¬ Scratch.checkExit {frame with outgoing := [(1,true),(1,true)]} := by decide +kernel
example : ¬ Scratch.checkExit {frame with outgoing := [(1,true)]} := by decide +kernel
end RegionChecks
