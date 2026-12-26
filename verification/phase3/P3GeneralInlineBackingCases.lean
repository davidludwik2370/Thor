import P3GeneralInlineBacking

namespace Production.Standard.General.History.SourcePlace.Inline.Backing.Tests
open PartC Lifetime Control
set_option autoImplicit false
set_option maxRecDepth 5000

def idAt (n : Nat) : Site := ("borrow.thor",n,n+1)
def home (n : Nat) := General.slot (idAt n,[]) false 0

-- The reference is in a field of the second record. Repeating the
-- object number and ticket on growth rules out testing either alone.
def int : Form := .leaf Calls.wordInt 8
def pair : Form := .record (idAt 1,[]) "Pair"
  [("x",idAt 2,int),("y",idAt 3,int)]
def row : Form := .record (idAt 4,[]) "Row"
  [("flag",idAt 5,.leaf Calls.boolean 1),("data",idAt 6,.leaf (header .slice pair) 8)]

def place (w : Window) (ticket : Nat) (count : Nat)
    (typed : selected (.fixed count row) [.item false 1,.field "data"] =
      some (.leaf (header .slice pair) 8)) :
    Option (Held (header .slice pair)) := do
  let t := (Form.fixed count row).format.repr
  if size : w.size = t.width then
    let rows : Location := ⟨.fixed count row,
      ⟨⟨home 10,[],⟨w,size⟩,fun _ => none⟩,ticket,[]⟩⟩
    atPath rows [.item false 1,.field "data"] (.leaf (header .slice pair) 8) typed
  else none

def address (root : Location) : Option Location := do
  let child ← descend root [.item false (-1),.field "y"]
  child.address (home 11)

def current (h : Heap) (y : Location) :=
  h.shared.owners.lookup (Production.origin y.origin.allocation.base) == y.origin.epoch

def whole (w : Window) (ticket : Nat) : Option (Held (Form.fixed 2 row).format.repr) :=
  if size : w.size = (Form.fixed 2 row).format.repr.width then
    some ⟨⟨home 14,[],⟨w,size⟩,fun _ => none⟩,ticket,[]⟩
  else none

def relocation (locked : Bool) : Option (List Nat) := do
  let (w,h) := claim ⟨Literal.initial,1⟩ 12 7 ⟨"pairs",List.replicate 32 0,[]⟩
  let cells ← if eq : w.size = (Form.fixed 2 pair).format.repr.width then
      acquire (t := (Form.fixed 2 pair).format.repr) h (idAt 9,[]) false 0 ⟨w,eq⟩
        (fun _ => if locked then some (idAt 9) else none)
    else none
  let value ← save .slice pair 2 2 cells
  let (outer,h) := claim h 26 6 ⟨"rows",List.replicate 48 0,[]⟩
  let slot ← place outer 6 2 rfl
  let (h,stamps) ← store (.leaf (header .slice pair) 8) h (fun _ => none) slot value
  let bound := withHome slot (home 21)
  let .place prior ← cross h stamps .slice pair bound | none
  let image ← load (.leaf (header .slice pair) 8) h stamps bound
  let (unchanged,h0,initial) ← reserve h stamps outer 48 26 6
  let .place again ← cross h0 initial .slice pair slot | none
  -- Copy the entire record array into an unrelated allocation. The
  -- rights at data must survive its nonzero offset and field padding.
  let rows ← load (.fixed 2 row) h stamps (← whole outer 6)
  let (dup,h) := claim h 31 16 ⟨"copy",List.replicate 48 0,[]⟩
  let (h,stamps) ← store (.fixed 2 row) h stamps (← whole dup 16) rows.copy
  let other ← place dup 16 2 rfl
  let (fresh,k,later) ← reserve h stamps outer 96 26 6
  let mapped ← place fresh 6 4 rfl
  let .place result ← cross k later .slice pair mapped | none
  let .place copied ← follow .slice pair image.copy (home 30) [] [] | none
  let .place sibling ← cross k later .slice pair other | none
  let renewed := Flow.reissue k w.base 7
  let (b,newHeap) := replaceBlock k w.base 12 7 ⟨"pairs",List.replicate 32 0,[]⟩
  let .place stale ← cross newHeap later .slice pair mapped | none
  let key ← descend result [.item false (-1),.field "y"]
  let p := address result
  guard (unchanged == outer && (cross k later .slice pair bound).isNone)
  guard (current k prior && current k result && current k copied && current k sibling)
  guard (!current renewed result && !current newHeap stale && !current newHeap key)
  guard (key.origin.allocation.owner.isNone && b.base != w.base)
  guard ([prior,again,result,copied,sibling].all fun loc =>
    (address loc).isSome == !locked && loc.origin.epoch == some 7)
  guard (p.any (current k) == !locked && !p.any (current renewed) && !p.any (current newHeap))
  return [(route bound).allocation.base.offset,(route mapped).allocation.base.offset,
    key.origin.allocation.base.offset,key.origin.allocation.size]

theorem relocationRights :
    relocation false = some [32,32,24,8] ∧ relocation true = some [32,32,24,8] := by
  constructor <;> cbv

-- A nil slice and an empty live slice both have length zero. Only
-- the latter retains the real target, including a nonzero offset.
def empty (nil : Bool) : Option (Option Nat) := do
  let raw : Value := ⟨"slice-header",List.replicate 16 0,
    if nil then [] else [(0,⟨2,3,32⟩)]⟩
  let img : Gather.Element (header .slice int) :=
    ⟨⟨⟨raw,rfl,rfl⟩,fun _ => none⟩,fun _ => if nil then none else some 8⟩
  match ← follow .slice int img (home 1) [] [] with
  | .nil => return none
  | .place atEnd =>
    guard (atEnd.origin.allocation.size == 0 && (atEnd.child (.item false (-1))).isNone)
    return some atEnd.origin.allocation.base.offset

theorem empties : empty true = some none ∧ empty false = some (some 32) := by
  constructor <;> cbv

-- Store overlapping part of one word. The sibling word retains its
-- own epoch, even if both used to point at the same allocation.
def overlap (offset : Nat) :=
  let root : Ref := ⟨11,17,0⟩
  let bit : Gather.Element Calls.boolean := ⟨⟨⟨⟨"bool",[0],[]⟩,rfl,rfl⟩,
    fun _ => none⟩,fun _ => none⟩
  let updates := overwrite (.leaf Calls.boolean 1) (fun _ => some ⟨7,fun _ => none⟩) (shift root offset) bit
  (epoch updates root, epoch updates (shift root 8), epoch updates {root with generation := 18})

theorem separate :
    overlap 7 = (none,some 7,some 7) ∧ overlap 8 = (some 7,none,some 7) := by
  constructor <;> cbv

-- A dynamic array's accessible extent is its count. Selection from
-- spare capacity fails. A pointer reached through its last element
-- keeps the original ticket, including across another copy.
def multiple : Option (List Nat × List Bool) := do
  let base : Ref := ⟨16,2,0⟩
  let x : Held (referent .dynamic pair 3).format.repr :=
    ⟨⟨home 1,[],⟨⟨base,48,true,some 7⟩,rfl⟩,fun _ => none⟩,7,[]⟩
  let value ← save .dynamic pair 2 3 x
  let .place visible ← follow .dynamic pair value.copy (home 2) [] [] | none
  let cell ← atPath ⟨.fixed 3 pair,x⟩ [.item false 1,.field "y"] int rfl
  let pointer ← save .pointer int 1 1 cell
  let .place y ← follow .pointer int pointer.copy (home 3) [] [] | none
  let result ← address visible
  let bad := {value with epoch := fun _ => none}
  return ([visible.origin.allocation.size,y.origin.allocation.base.offset],
    [(visible.child (.item false 2)).isSome,
     y.origin.allocation == result.origin.allocation, y.origin.epoch == some 7,
     (save .dynamic pair 4 3 x).isSome,
     (follow .dynamic pair bad (home 2) [] []).isSome,
     (save .pointer int 0 1 cell).isSome])

theorem extents : multiple = some ([32,24],[false,true,true,false,false,false]) := by cbv

end Production.Standard.General.History.SourcePlace.Inline.Backing.Tests
