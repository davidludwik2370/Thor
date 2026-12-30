import MsRoutines
import MsTable

namespace Practical.Memory.Containers
open PartC Production Production.Standard Production.Standard.General
open Practical.Cleanup Program Cases Inspect
set_option autoImplicit false

-- A normalized integer is a single byte for these observations.
-- Read it from the selected backing, including after a physical copy.
def load (h : Heap) (s : Slice) : Mirror.Result :=
  if s.size != 1 then .gap else if ok h s then
    match readable h s.ptr.window s.start s.size with
    | some (block,j) => (block.bits[j]?.map Mirror.Result.success).getD .gap
    | none => .gap
  else .readFault

theorem loaded {h s n} (seen : load h s = .success n) :
    s.size = 1 ∧ current h s ∧ ∃ b j, readable h s.ptr.window s.start s.size = some (b,j) ∧
      b.bits[j]? = some n := by
  unfold load at seen
  split at seen
  · contradiction
  rename_i width
  split at seen
  · rename_i yes
    split at seen
    · rename_i b j found
      cases bytes : b.bits[j]? with
      | none => simp [bytes] at seen
      | some k =>
        simp [bytes] at seen
        exact ⟨by simpa using width,read yes,b,j,found,by rw [seen] at bytes; exact bytes⟩
    · contradiction
  · contradiction

def bytes (xs : List Nat) : Value := ⟨"values",xs,[]⟩
def left := claim empty 1 0 (bytes [11,12,13])
def right := claim left.2 2 1 (bytes [21,22,23])
def row (w : Window) (i : Nat) : Slice := ⟨issued w w.base.object,i,1⟩

def growth (cap offset repair : Nat) (flag : Bool) : Mirror.Result :=
  let data := bytes ([11,12,13] ++ List.replicate (cap-3) 0)
  let old := claim empty 7 0 data
  let (_,h,next,_) := Space.reserve old.2 (some old.1) data (if flag then 4 else 3) (some 7)
  match next with
  | none => .gap
  | some fresh =>
    -- Only a refreshed, actually selected view can see the fresh block.
    let saved := row old.1 offset
    let current := if flag && (repair == 1 || repair == 2) then row fresh offset else saved
    load h (if repair == 2 then saved else current)

def maps (edit source offset drop : Nat) (flag : Bool) : Mirror.Result :=
  let (header,h) := claim right.2 3 9 (payload 16)
  let t := issued header 3
  let alias := {t with window := {header with owner := none,mutable := false}}
  let prior := Table.putAt (fun _ _ => none) t 0 ⟨[],[row left.1 offset]⟩
  let removed := match edit with
    | 1 => Table.write prior t 0 none
    | 2 => fun _ _ => none
    | _ => prior
  let table := if flag then Table.putAt removed t (if edit == 3 then 1 else 0)
      ⟨[],[row right.1 offset]⟩ else prior
  let target := if source == 2 then alias else t
  let entry := (if source == 0 then prior else table) target.window.base 0
  match entry with
  | some ⟨_,[item]⟩ =>
    if Table.lookupOK h target [] entry.toList then
      load (retire (retire h header.base) (if drop == 0 then left.1.base else right.1.base)) item
    else .gap
  | _ => .gap

def keys (op edit timing : Nat) (flag : Bool) : Mirror.Result :=
  let (original,h) := claim left.2 3 0 (payload 16)
  let (target,k) := if op == 0 then (original,h) else claim h 4 0 (payload 16)
  let k := if op == 0 then k else retire k original.base
  let key := row left.1 0
  let slot : Table.Slot := ⟨[key],[]⟩
  let t := issued target target.base.object
  let db := Table.putAt (fun _ _ => none) t 0 slot
  let db := if !flag then db else match edit with
    | 1 => fun _ _ => none
    | _ => Table.write db t (if edit == 0 then 0 else 1) none
  let live := if timing == 0 then k else retire k left.1.base
  let hit := db target.base 0
  if Table.lookupOK live t [] hit.toList then .success hit.isSome.toNat else .readFault

def arena (offset select : Nat) (flag : Bool) : Mirror.Result :=
  let saved := row left.1 offset
  if flag then
    let cleared := Standard.Arena.after right.2 [left.1]
    if select == 1 then load cleared (row right.1 offset)
    else if select == 0 then load cleared saved
    else
      let (fresh,h) := claim cleared 1 0 (bytes [31,32])
      load h (if select == 2 then row fresh offset else saved)
  else load right.2 saved

-- The operation tags are closed. An out-of-domain packet must never
-- take a catch-all branch that happens to match an expected observation.
def result (xs : List Nat) (flag : Bool) : Mirror.Result :=
  match xs with
  | [0,c,i,r] => if (c != 3 && c != 8) || i > 1 || r > 3 then .gap else growth c i r flag
  | [1,e,s,i,d] => if e > 3 || s > 2 || i > 1 || d > 1 then .gap else maps e s i d flag
  | [2,k,e,t] => if k > 3 || e > 2 || t > 2 then .gap else keys k e t flag
  | [3,i,s] => if i > 1 || s > 3 then .gap else arena i s flag
  | [4,s,o,e,c,d] =>
    if s > 1 || o > 1 || e > 2 || c > 3 || d > 1 then .gap else Routines.elements s o e c d flag
  | [5,n,a,d,p] => if n > 3 || a > 3 || d > 1 || p > 1 then .gap else Routines.loop n a d p flag
  | [6,o,s,d] => if o > 1 || s > 1 || d > 1 then .gap else Routines.compose o s d flag
  | [7,d,f,c,t] => if d > 1 || f > 1 || c > 3 || t > 3 then .gap else Routines.exits d f c t flag
  | [8,o,r,s,i] => if o > 1 || r > 2 || s > 1 || i > 1 then .gap else Routines.special o r s i flag
  | [9,n,d,c] => if n == 0 || n > 65 || d > 1 || c > 1 then .gap else Routines.pressure n d c flag
  | _ => .gap

def rows (filename : System.FilePath) : IO Unit := do
  for (line,i) in (← IO.FS.lines filename).zipIdx do
    let some packet := (line.splitOn " ").mapM String.toNat? | throw (IO.userError "bad container packet")
    IO.println s!"containers {i} {Mirror.text (result packet true)} {Mirror.text (result packet false)}"

end Practical.Memory.Containers
