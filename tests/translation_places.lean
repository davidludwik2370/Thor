import ThorPlaceComposition

namespace PlaceTests
open ThorExpressions ThorPlaceBounds ThorPlaceMemory ThorAssignments
open ThorPlaceOps (localAt readAt atIndex subview op Sequence)
open ThorCompositionPilot (World)
open ThorTyped (Site Config Fault Event)
open ThorFrontInfer (Ty)
open ThorLocalTyping (atom intLiteral)

set_option maxRecDepth 40000
set_option maxHeartbeats 30000000

def el := atom "int"
def vec := Ty.wrap "[]" el
def seq : Sequence := ⟨vec,el,1⟩
def p (n : Nat) : Site := ⟨2,n,n+1⟩
def area (r a n : Nat) : Area := ⟨r,a,n,true⟩
def old : Frame := ⟨1,0,3,1,true⟩
def other : Frame := ⟨2,0,2,1,true⟩
def header := area 0 0 5
def initial : World :=
  {state := {memory := {
    heap := {live := [true,true,true]}, cells := [(0,(encode vec old).cells),(1,[2,3,5]),(2,[7,8])]}}}

-- A linked effectful operation used at arbitrary depths in either
-- interpreter. Values and event order are observed independently.
inductive Change where
  | mark
  | replace (a : Area) (ys : Cells)
  | retire (r : Nat)
  | stop
  | spin

structure Action where
  code : Nat
  action : Change
  result : Pack

def act (a : Action) (w : World) : Outcome :=
  let s := w.state
  let u := {w with state := {s with events := s.events ++ [.output ⟨0,0,0⟩ a.code]}}
  match a.action with
  | .mark => .ok u a.result
  | .replace d ys => .ok (put true u d ys) a.result
  | .retire r =>
    let m := s.memory
    .ok {u with state := {u.state with memory := {m with heap := m.heap.drop r}}} a.result
  | .stop => fault (p a.code) .panic u
  | .spin => .diverge {u with exit := some (.diverges .silent)}

def calls : Engine World Action := ⟨fun a => ⟨[],a.result.map Value.ty⟩,fun a _ => act a⟩
theorem callsLink : Link calls calls id := by
  refine ⟨fun _ => rfl,?_,fun _ _ _ => rfl⟩
  intro a xs w _ u vs ok
  simp only [calls,act] at ok
  cases h : a.action <;> simp [h,fault] at ok <;> simp [calls,← ok.2]

abbrev Ops := Sum ThorExpressionOps.Op Action
abbrev Expr := ThorPlaceOps.Term Ops
def lib : ThorValues.MathPow := fun bits x y => bits+x+y
def ops (b : Bool) (c : Config) :=
  extend (extend (ThorExpressionOps.engine World b c.word lib) calls) (ThorPlaceOps.engine b c)
def signal : Signal World := fun n _ w => (n,w)
def back (c : Config := {}) := execute (ops true c) signal
def front (c : Config := {}) := evaluate (ops false c) signal
def num (x : Int) (t := el) : Value := ⟨t,[x]⟩
def literal (x : Int) (t := el) : Expr := .values [num x t]
def action (k : Nat) (mode : Change) (vs : Pack) : Expr :=
  .apply (.inl (.inr ⟨k,mode,vs⟩)) (.values [])
def mark (k : Nat) (x : Int) (mode := Change.mark) := action k mode [num x]
def rebind := Change.replace header (encode vec other).cells
def base := readAt (p 10) vec (localAt (I := Ops) (p 10) vec header)
def pos (x : Expr) (b := base) := atIndex (p 11) seq el b x
def get (x : Expr) (b := base) := readAt (p 12) el (pos x b)
def dest (i : Nat) (x : Expr) (t := el) (n := 1) : Destination Expr :=
  ⟨p i,(("dst",i),t),n,some x⟩
def discard : Destination Expr := ⟨p 23,(("_",23),el),1,none⟩
def stmt (ds : List (Destination Expr)) (x : Expr) : Assignment Expr := ⟨p 30,ds,x⟩
def moved (s : Assignment Expr) := emit (lower id) s
def run (s : Assignment Expr) (c : Config := {}) :=
  target (back c) c.word (moved s) initial
def eval (e : Expr) (c : Config := {}) := back c (lower id e) initial
def accepted (s : Assignment Expr) :=
  ThorPlaceComposition.check (ThorExpressionLink.shape (ops false {}).signatureOf) .w64 s
def inspectedStmt (s : Assignment Expr) :=
  ThorPlaceComposition.check (inspect (ops true {}).signatureOf) .w64 (moved s)

def world : Outcome → World
  | .ok w _ | .leave _ w | .diverge w => w
def failure (o : Outcome) : Option (Site × Fault) :=
  match (world o).exit with | some (.stopped site err) => some (site,err) | _ => none
def returned : Outcome → Option Pack
  | .ok _ xs => some xs
  | _ => none
def spun : Outcome → Bool
  | .diverge _ => true
  | _ => false
def events (o : Outcome) := (world o).state.events
def marks (o : Outcome) := (events o).filterMap fun e =>
  match e with | .output _ x => some x | _ => none
def data (o : Outcome) := cells (world o) 1
set_option synthInstance.maxSize 512
def recorded (o : Outcome) :=
  (returned o,spun o,failure o,events o,cells (world o) 0,data o,cells (world o) 2)

def first := dest 20 (pos (mark 1 0))
def second := dest 21 (pos (mark 2 (-3)))
def inputs : Expr := .pair (mark 3 42) (mark 4 43)
def overlap := stmt [first,second] inputs
example : accepted overlap && inspectedStmt overlap := by decide +kernel
example : recorded (run overlap) =
    recorded (source (front {}) .w64 overlap initial) := by decide +kernel
example : data (run overlap) = [43,3,5] := by decide +kernel
example : events (run overlap) =
    [Event.output ⟨0,0,0⟩ 1,.output ⟨0,0,0⟩ 2,.output ⟨0,0,0⟩ 3,
     .output ⟨0,0,0⟩ 4,.write 1 0 42,.write 1 0 43] := by decide +kernel

-- Capture the original descriptor, including its length, before a low
-- bound replaces it. A high bound then alters the old backing object.
def cut := subview (p 13) seq vec base (some (el,mark 1 (-2) rebind))
  (some (el,mark 2 3 (.replace (area 1 2 1) [71])))
def nested := eval (get (mark 3 (-1)) cut)
example : marks nested = [1,2,3] := by decide +kernel
example : returned nested = some [num 71] := by decide +kernel
example : cells (world nested) 0 = (encode vec other).cells := by decide +kernel
example : returned (eval cut) = some [encode vec ⟨1,1,2,1,true⟩] := by decide +kernel
example : returned (eval (get (mark 1 (-1) rebind))) = some [num 5] := by decide +kernel
example : failure (eval (get (literal (-1))) {fromEnd := false}) = some (p 11,.bounds) := by decide +kernel
example : failure (eval (get (literal 3)) {checked := false}) = some (p 11,.undefinedAccess) := by decide +kernel
def reversed := subview (p 13) seq vec base (some (el,mark 1 3)) (some (el,mark 2 1))
example : failure (eval reversed) = some (p 13,.bounds) := by decide +kernel
example : marks (eval reversed) = [1,2] := by decide +kernel

-- A bad bound is tested only after both bounds finish. A failing
-- operand prevents every subsequent operand from starting.
def interrupted (act : Change) :=
  subview (p 13) seq vec base (some (el,mark 1 4)) (some (el,mark 2 0 act))
example : failure (eval (interrupted .stop)) = some (p 2,.panic) := by decide +kernel
example : spun (eval (interrupted .spin)) = true := by decide +kernel
def paused := stmt [first,dest 21 (pos (mark 2 0 .spin))] inputs
example : spun (run paused) && marks (run paused) == [1,2] := by decide +kernel
def aborted := stmt [first,second] (.pair (mark 3 88) (mark 4 99 .stop))
example : failure (run aborted) = some (p 4,.panic) := by decide +kernel
example : data (run aborted) = [2,3,5] := by decide +kernel

-- Failure during commit leaves prior writes visible. Using an invalidated
-- generation is a model case only, never a native unchecked execution.
def last := dest 22 (localAt (p 22) el (area 2 1 1))
def late := stmt [first,last,second] (action 3 (.retire 2) [num 31,num 32,num 33])
example : accepted late && inspectedStmt late := by decide +kernel
example : data (run late) = [31,3,5] := by decide +kernel
example : failure (run late) = some (p 22,.undefinedAccess) := by decide +kernel
example : cells (world (run late)) 2 = [7,8] := by decide +kernel
def blocked := dest 24 (localAt (p 15) el ⟨1,1,1,false⟩)
example : failure (run (stmt [blocked] (mark 1 5))) = some (p 24,.malformed) := by decide +kernel
example : marks (run (stmt [blocked] (mark 1 5))) = [] := by decide +kernel

-- All conversions must fit before any commit, even when a late
-- destination is narrow and the first one is ready.
def narrow := atom "u8"
def small := dest 24 (localAt (p 15) narrow (area 1 2 1)) narrow
def convertStmt (n : Int) :=
  stmt [first,small] (.pair (mark 3 60) (literal n intLiteral))
example : data (run (convertStmt 255)) = [60,3,255] := by decide +kernel
example : failure (run (convertStmt 256)) = some (p 30,.malformed) := by decide +kernel
example : data (run (convertStmt 256)) = [2,3,5] := by decide +kernel
example : accepted (stmt [first] inputs) = false := by decide +kernel
example : inspectedStmt (stmt [first,last] (literal 0)) = false := by decide +kernel
example : accepted (stmt [first] (literal 1 narrow)) = false := by decide +kernel
example : accepted (stmt [dest 2 (literal 0)] (literal 1)) = false := by decide +kernel
example : accepted (stmt [{first with address := none}] (literal 1)) = false := by decide +kernel
example : accepted (stmt [{discard with address := first.address}] (literal 1)) = false := by decide +kernel

-- One producer, four fields and three distinct widths including a
-- zero-sized field. The discarded middle result still consumes a slot.
def obj := atom "Object"
def pair := atom "Pair"
def empty := atom "Unit"
def grouped : Expr :=
  .apply (.inl (.inl (.unpack obj [pair,el,empty,el] [2,1,0,1])))
    (action 7 .mark [⟨obj,[10,11,12,13]⟩])
def full := localAt (I := Ops) (p 18) obj (area 1 0 3)
def fieldAt (off n : Nat) (t : Ty) := op (p 15) (.select obj t off n) full
def group := stmt [dest 20 (fieldAt 0 2 pair) pair 2, discard,
    dest 21 (fieldAt 3 0 empty) empty 0, dest 22 (fieldAt 2 1 el)] grouped
example : accepted group && inspectedStmt group := by decide +kernel
example : marks (run group) = [7] := by decide +kernel
example : data (run group) = [10,11,13] := by decide +kernel
example : failure (eval (fieldAt 2 2 pair)) = some (p 15,.malformed) := by decide +kernel
def whole := dest 23 full obj 3
def object : Expr := .values [⟨obj,[4,6,8]⟩]
example : data (run (stmt [whole,first] (.pair object (get (literal 1))))) =
    [3,6,8] := by decide +kernel
example : data (run (stmt [first,whole] (.pair (get (literal 1)) object))) =
    [4,6,8] := by decide +kernel
def array := op (p 10) (.array ⟨obj,el,1⟩ 3) full
def mult := op (p 10) (.array ⟨obj,pair,2⟩ 1) (fieldAt 0 2 pair)
example : returned (eval (readAt (p 15) pair
    (atIndex (p 14) ⟨obj,pair,2⟩ el mult (literal (-1))))) =
    some [⟨pair,[2,3]⟩] := by decide +kernel
example : failure (eval (op (p 8) (.array ⟨obj,el,1⟩ 4) full)) =
    some (p 8,.malformed) := by decide +kernel
example : data (run (stmt [dest 1 (atIndex (p 11) ⟨obj,el,1⟩ el array
    (literal (-1)))] (literal 99))) = [2,3,99] := by decide +kernel

def pow := ThorExpressionOps.Op.binary el el .pow
def updateWith (rhs : Expr) := ThorPlaceComposition.modify (back {}) .w64 lib pow
  (mapDest (lower id) first) (lower id rhs) initial
def mutate := mark 2 2 (.replace (area 1 0 1) [4])
example : data (updateWith mutate) = [16,3,5] := by decide +kernel
example : marks (updateWith mutate) = [1,2] := by decide +kernel
example : failure (updateWith (mark 2 2 (.retire 1))) =
    some (p 20,.undefinedAccess) := by decide +kernel
example : data (updateWith (mark 2 2 rebind)) = [4,3,5] := by decide +kernel
example : data (updateWith (mark 2 (-1))) = [2,3,5] := by decide +kernel
example : returned (updateWith (mark 2 (-1))) = none := by decide +kernel

-- UTF-8 at a byte boundary and inside an encoded code point.
def str := atom "string"
def sample : Expr := .values [⟨str,ThorIndexStorage.bytes "xé"⟩]
def readByte (e : Expr) (i : Int) :=
  op (p 32) (.packed ⟨str,narrow,1⟩ none el) (.pair e (literal i))
def mid := op (p 33) (.substring str str (some el) (some el))
  (.pair sample (.pair (literal 1) (literal (-1))))
example : returned (eval (readByte sample (-1))) = some [num 169 narrow] := by decide +kernel
example : returned (eval (readByte mid 0)) = some [num 195 narrow] := by decide +kernel
example : failure (eval (readByte mid 1)) = some (p 32,.bounds) := by decide +kernel
example : returned (eval (op (I := Ops) (p 33) (.packed ⟨obj,pair,2⟩ (some 2) el)
    (.pair (.values [⟨obj,[1,2,3,4]⟩]) (literal (-1))))) =
    some [⟨pair,[3,4]⟩] := by decide +kernel

-- Mutate *target* code. Several bad translations preserve all type tags
-- and even the final contents. Observable order must still distinguish them.
def original := moved overlap
def badRun (s : Assignment (Target (Sum Ops ThorPlaceOps.At))) :=
  target (back {}) .w64 s initial
def reversedDst := {original with dst := original.dst.reverse}
def repeatedDst := {original with dst := List.replicate 2 (mapDest (lower id) first)}
def reversedRhs := {original with rhs := lower id (.pair (mark 4 43) (mark 3 42))}
def ignoresOne := {original with dst := original.dst.take 1}
example : data (badRun reversedDst) = data (run overlap) := by decide +kernel
example : recorded (badRun reversedDst) ≠ recorded (run overlap) := by decide +kernel
example : recorded (badRun repeatedDst) ≠ recorded (run overlap) := by decide +kernel
example : data (badRun reversedRhs) ≠ data (run overlap) := by decide +kernel
example : failure (badRun ignoresOne) = some (p 30,.malformed) := by decide +kernel
def changed := stmt [first] (mark 3 12 rebind)
def recapture := {moved changed with dst := [mapDest (lower id)
  (dest 20 (localAt (p 11) el (area 2 0 1)))]}
example : data (run changed) = [12,3,5] := by decide +kernel
example : data (badRun recapture) ≠ data (run changed) := by decide +kernel
example : data (updateWith mutate) ≠ [4,3,5] := by decide +kernel
example : returned nested ≠ some [num 8] := by decide +kernel

def projection (norm : Bool) (n : Nat) (low high : Option Int) :=
  let boundArg := fun x => (x : Option Int).map (fun i => (el,literal i))
  let f := {old with length := n}
  let e := subview (p 31) seq vec (.values [encode vec f]) (boundArg low) (boundArg high)
  let obs := eval e {fromEnd := norm}
  match returned obs with
  | some [v] => (ThorPlaceBounds.decode v).map (fun (a : Frame) => (a.first,a.length))
  | _ => none

def keyAt (c : Config) (t : Ty) (i : Int) :=
  (key c (num i t)).map ThorIndexStorage.integer
def look (c : Config) (t : Ty) (i : Int) :=
  let e := atIndex (p 11) seq t base (literal i t)
  failure (eval e c)

-- Replay the native overlap matrix through both interpreters. Marks
-- only log an event. The marked loads below are pure and in range.
def plus (x : Expr) (byN : Int) : Expr :=
  .apply (.inl (.inl (.binary el el .add))) (.pair x (literal byN))

def matrix (i j : Int) (expected : Cells) : Bool :=
  let s := stmt [dest 20 (pos (mark 1 i)),dest 21 (pos (mark 2 j))]
    (.pair (plus (get (mark 3 j)) 10) (plus (get (mark 4 i)) 20))
  let start := source (front {}) .w64 s initial
  let result := run s
  accepted s && inspectedStmt s && returned result == some [] &&
    marks result == [1,2,3,4] && data result == expected &&
    decide (recorded result = recorded start)

end PlaceTests
