import P3RowApplications

namespace Production.Standard.Packages.RowResults
open PartC Contracts.Rows
open Tests (substitute)
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 85000000

def saved := include_str "fixtures/row_results/main.thor"

def count (text : String) : Option Nat := do
  let .accepted _ scripts ← inspectRow text | none
  return scripts.length

-- On first success there is spare capacity. A failed first append
-- permits both possibilities on the next attempt, for three in all.
example : count demo = some 2 := by decide +kernel
example : count saved = some 3 := by decide +kernel
theorem correlated : trial saved 100 = some expected := by decide +kernel
example : trial (substitute saved "data, true" "data, false") 100 = some [] := by decide +kernel

def before := substitute demo "    clear_rows(rows)"
  "    alias := rows[1]\n    alias[0] = 23; fmt.println(alias[0])\n    clear_rows(rows)\n    "
def after := substitute demo "    clear_rows(rows)"
  "    alias := rows[1]\n    \n    clear_rows(rows)\n    fmt.println(alias[0])"

-- Validity here is independent of which operations the shipped
-- contract checker can establish. See the paired native comparison.
theorem beforeRelease : trial before 100 = some [Blocks.newline 17,Blocks.newline 23] := by
  decide +kernel
example : (inspectRow after).isNone := by decide +kernel
example : (inspectRow (substitute demo "delete(next)" "")).isNone := by decide +kernel
example : (inspectRow (substitute demo "delete(rows)" "")).isNone := by decide +kernel
example : (inspectRow (substitute demo "delete(saved)" "delete(saved); delete(saved)")).isNone :=
  by decide +kernel
example : (inspectRow (substitute demo "    saved: []int" "    saved := make([]int, 1)")).isNone :=
  by decide +kernel

-- Exercise actual exported procedure entry. Results are observed in
-- caller memory, not inferred from the outcome of the contract audit.
def external (name : String) (args : List Value) (h : Heap) : Option (List Flow.Answer) := do
  let .accepted hs scripts ← inspectRow demo | none
  let alternatives ← Caller.invoke hs name args h.shared
  alternatives.mapM fun cursor =>
    Flow.finish (m := Caller.machine scripts (Caller.invoke hs)) 100
      (Authority.enter h.shared args,Caller.State.running cursor)

def ptr (ty : String) (dst : Window) : Value := ⟨ty,List.replicate 8 0,[(0,dst.base)]⟩

def slot (keep : Bool) : Option Bool := do
  let (src,h) := claim ⟨Literal.initial,1⟩ 1 5 (Caller.emptyValue 1 false)
  let (dst,h) := claim h 2 7 (Caller.emptyValue 2 false)
  let data ← Calls.encode (.view src)
  let flag ← Calls.encode (.flag keep)
  let [a] ← external "put" [ptr "^[]int" dst,data,flag] h | none
  guard (a.result == .returned [flag] && a.output.isEmpty)
  if !keep then return a.shared == h.shared
  let cell ← a.shared.objects.lookup dst.base
  return bytesAt 8 cell 0 16 "[]int" == data &&
    a.shared.owners.lookup src.base == some 6 && a.shared.owners.lookup dst.base == some 7 &&
    a.shared.objects.lookup src.base == h.shared.objects.lookup src.base

example : slot true = some true := by decide +kernel
example : slot false = some true := by decide +kernel

-- A real full list. Every child has separate storage, and a
-- sentinel after the public header represents opaque allocator state.
def fullList (dup : Bool) : Option (Heap × Window × Window × Window × List Value) := do
  let (src,h) := claim ⟨Literal.initial,1⟩ 10 30 (Caller.emptyValue 1 false)
  let mut state := h
  let mut initial := Caller.emptyValue 8 true
  let mut children := []
  for i in List.range 8 do
    let (row,nextHeap) := claim state (20+i) 11 (Caller.emptyValue 2 false)
    state := nextHeap
    let data ← Calls.encode (.view (if dup && i == 7 then src else row))
    initial := overwrite 8 initial (16*i) data
    children := data::children
  let (block,heap) := claim state 40 20 initial
  let header := Caller.descriptor block 8
  let (dst,heap) := claim heap 50 15 {header with bits := header.bits ++ [71,89]}
  return (heap,dst,block,src,children.reverse)

def push (h : Heap) (dst data : Window) := do
  external "push" [ptr "^[dynamic][]int" dst,← Calls.encode (.view data)] h

def relocate : Option Bool := do
  let (h,dst,block,src,children) ← fullList false
  let attempts ← push h dst src
  let good ← Calls.encode (.flag true)
  let bad ← Calls.encode (.flag false)
  guard (attempts.length == 2)
  let [success] := attempts.filter (·.result == .returned [good]) | none
  let [failure] := attempts.filter (·.result == .returned [bad]) | none
  guard (failure.shared == h.shared)
  let final := success.shared
  let updated ← final.objects.lookup dst.base
  let [(0,fresh)] := updated.references | none
  let w ← Caller.owned ⟨final,100⟩ fresh (16*16)
  let table ← final.objects.lookup fresh
  let rows := children ++ [← Calls.encode (.view src)]
  return (final.objects.lookup block.base).isNone && (final.owners.lookup block.base).isNone &&
    final.owners.lookup src.base == some 31 && updated.bits.drop 24 == [71,89] &&
    bytesAt 8 updated 0 24 "[dynamic][]int" == Caller.descriptor w 9 &&
    rows.zipIdx.all fun (v,i) => bytesAt 8 table (16*i) 16 "[]int" == v &&
      v.references.all fun pair => final.objects.lookup pair.2 == h.shared.objects.lookup pair.2

theorem growing : relocate = some true := by decide +kernel

def overlap : Option Bool := do
  let (h,dst,_,src,_) ← fullList true
  return (push h dst src).isNone
example : overlap = some true := by decide +kernel

end Production.Standard.Packages.RowResults
