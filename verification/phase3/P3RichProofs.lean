import P3CallSteps

namespace Production.Standard.Interpolation
open PartC Calls
open ThorHelperText (write layout aligned width_law bodyLen)
open ThorFrontResolve (spelling)
set_option autoImplicit false

-- The width law is about runes after grouping, not UTF-8 bytes.
theorem widthLaw {s v flags body} (ready : prepare s v = some (flags,body)) (n : Nat) :
    render s n v = some (spelling (String.ofList (write flags n body))) ∧
      (layout flags n body).length = max n (bodyLen flags body) := by
  constructor
  · simp [render,ready,aligned]
  · rw [← aligned]
    exact width_law _ _ _

-- The only use of the width program is after the value and before
-- the field operation. Any cleanup follows the read of the value.
theorem ordered {h : Hole} {sub : List Node → Option Expr}
    {spec p v xs q w pre post}
    (fmt : h.format = some spec) (dynamic : spec.width = none)
    (body : h.width = some xs) (loc : region h.value = some p)
    (atWidth : region xs = some q)
    (value : sub h.value = some v) (width : sub xs = some w)
    (typed : v.ty = some .int) (integerWidth : w.ty = some .int)
    (valid : allowed "int" spec = true) (digitsOnly : integral spec = true)
    (borrow : v.borrow = (pre,post)) :
    holeCode sub h = some (pre ++ (w.code ++ [.format (.field p q spec)]) ++ post) := by
  simp [holeCode,fmt,loc,value,typed,valid,digitsOnly,guard,body,dynamic,
    atWidth,width,integerWidth,Expr.consume,borrow]

theorem borrowing {e : Expr} {p n}
    (endAt : e.code.getLast? = some (.format (.finish p n false))) (use : List Step) :
    e.consume use = e.code ++ [.bind p p,.read p p] ++ use ++ [.free p p false] := by
  simp [Expr.consume,Expr.borrow,endAt]

theorem handedOver {e : Expr} {p n}
    (endAt : e.code.getLast? = some (.format (.finish p n true))) (use : List Step) :
    e.consume use = e.code ++ use := by
  simp [Expr.consume,Expr.borrow,endAt]

-- A consumer can delay a release but cannot erase or duplicate it.
theorem retained (xs : List Step) :
    (keepAlive xs).1 ++ (keepAlive xs).2 = xs := by
  have cut (a b : List Step) (h : a <+: b) :
      (b.drop a.length).reverse ++ a.reverse = b.reverse := by
    obtain ⟨tail,rfl⟩ := h
    simp
  exact (cut _ _ (List.takeWhile_prefix (l := xs.reverse) cleanupStep)).trans
    (List.reverse_reverse _)

theorem nested (s : List Step) (p q : Site) (key : String) (arity : Nat)
    (use : List Step) :
    Expr.consume ⟨some (.info .text),s ++ [.call p key arity,.free q q false],false⟩ use =
      (s ++ [.call p key arity]) ++ use ++ [.free q q false] := by
  simp [Expr.consume,Expr.borrow,keepAlive,cleanupStep,List.takeWhile, List.reverse_append]

theorem two {x y : Expr} {before first after second} (a : x.borrow = (before,first))
    (b : y.borrow = (after,second)) (op : Step) :
    callCode [x,y] op = before ++ after ++ [op] ++ second ++ first := by
  simp [callCode,a,b]

-- The returned header is transferred without allocation, reticketing
-- or copying any bytes. Internal returns use the existing shared heap.
theorem forward (f parent : Frame) (saved : List Frame) (w : Window)
    (slot : f.stack = [.textOwner w]) (fs : Package) (heap : Heap) :
    Flow.perform (machine fs) heap (Flow.Instruction.advance none none
      (State.mk {parent with stack := f.stack ++ parent.stack} saved)) =
      .inr ⟨none,none,none,heap,⟨{parent with stack := .textOwner w::parent.stack},saved⟩⟩ ∧
    resume f (parent::saved) = some (.advance none none
      ⟨{parent with stack := .textOwner w::parent.stack},saved⟩) := by
  simp [resume,slot]
  rfl

-- Combining pieces uses the original source order, even with unrelated
-- live operands below the string. The fresh header is the only result.
theorem combined (s : State) (fs : Package) (p manual todo pending outer)
    (chunks rest : List Datum) (values : List ThorInput.Bytes)
    (ready : s.frame.stack = chunks.reverse ++ rest)
    (each : chunks.mapM chunk = some values) :
    advance s (.format (.finish p chunks.length manual)) todo pending outer fs =
      some (.allocate p p.2.1 p.2.1 ⟨"string",values.flatten,[]⟩ fun w =>
        ⟨{s.frame with stack := .textOwner w::rest, scopes := ⟨todo,pending⟩::outer},s.saved⟩) := by
  simp [advance,ready,guard,each]

theorem negative (s : State) (fs : Package) (p q spec todo pending outer rest v)
    {n : BitVec 64} (bad : n.toInt < 0)
    (ready : s.frame.stack = .number n::v::rest) :
    advance s (.format (.field p q spec)) todo pending outer fs =
      some (.stop (.trapped q "width")) := by
  simp [advance,ready,bad]

-- Reading an owned string must consult the shared heap, including if
-- the width expression or another alias has released the allocation.
theorem inspect (s : State) (fs : Package) (p q spec todo pending outer rest w)
    {n : BitVec 64} (width : ¬ n.toInt < 0)
    (ready : s.frame.stack = .number n::.textOwner w::rest) :
    advance s (.format (.field p q spec)) todo pending outer fs =
      some (.load p w 0 w.size "string" fun data =>
        ⟨{s.frame with stack := .number n::.record data::rest, scopes := ⟨.format (.field p q spec)::todo,pending⟩::outer},s.saved⟩) := by
  simp [advance,ready,width]

theorem deferred (fs : Package) (p slot w pending todo outer result saved)
    (cells : List (Site × Datum)) (final : cells.lookup slot = some (.textOwner w)) :
    step fs ⟨⟨⟨todo,(p,slot)::pending⟩::outer,cells,result,true⟩,saved⟩ =
    .release p w ⟨⟨⟨[],pending⟩::outer,cells,result,true⟩,saved⟩ := by
  simp [step,next?,final,releaseValue,chunk,Datum.storage]

-- Only the reference-free empty representation lacks a release
-- ticket. A zero-sized owned window still takes the ordinary step.
theorem emptyLiteral (p : Site) (s : State) :
    releaseValue p (textChunk []) s = some (.advance none none s) := rfl

theorem borrowedLiteral (p : Site) (s : State) (b : Nat) (bs : List Nat) :
    releaseValue p (textChunk (b::bs)) s = none := rfl

theorem zeroOwner (p : Site) (s : State) (w : Window) :
    releaseValue p (.textOwner {w with size := 0}) s =
      some (.release p {w with size := 0} s) := rfl

end Production.Standard.Interpolation
