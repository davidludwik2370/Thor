import ThorInvokePlan

/- One fresh logical generation per activation. Copy parameter values,
   including their references. Only retire the frame on return, leaving
   writes through arguments and every other live generation intact. -/
namespace ThorInvokeFrame
open ThorInvokePlan
open ThorExpressions (Pack Value Out Has)
open ThorTyped (Key Site Config)
open ThorCompositionPilot (World)
open ThorPlaceBounds (Area)
open ThorPlaceMemory (Cells cells fault)
open ThorRegionExit (Env Returns Route Result)
open ThorLocalTyping (Id)

structure Header where
  profile : Profile
  cfg : Config
  results : List (Id × Value)
  locals : Pack := []
  promoted : Bool := false
  handler : Nat → Route := fun _ => .panic ⟨0,0,0⟩

def Header.valid (h : Header) (xs : Pack) : Bool :=
  xs.map Value.ty == h.profile.args &&
  h.results.map (fun x => x.2.ty) == h.profile.results &&
  (!h.promoted || h.profile.pureFn)

structure Layout where
  root : Nat
  args : List Area
  results : List Area
  locals : List Area
  deriving DecidableEq, Repr

def offsets (g : Nat) : Nat → Pack → List Area
  | _,[] => []
  | i,x::xs => ⟨g,i,x.cells.length,true⟩ :: offsets g (i+x.cells.length) xs

def flat (xs : Pack) := xs.flatMap Value.cells
def layout (g : Nat) (h : Header) (xs : Pack) : Layout :=
  let ys := h.results.map Prod.snd
  let n := (flat xs).length
  ⟨g,offsets g 0 xs,offsets g n ys,offsets g (n+(flat ys).length) h.locals⟩

def values (h : Header) (xs : Pack) : Pack := xs ++ h.results.map Prod.snd ++ h.locals

def environment (lib : ThorValues.MathPow) (h : Header) (l : Layout) (p : Site) : Env :=
  let slots : List ThorAssignments.Saved := (h.results.zip l.results).map fun ((id,v),a) =>
    ⟨p,(id,v.ty),some a⟩
  ⟨h.cfg,⟨slots,h.results.map Prod.snd,h.promoted⟩,h.handler,lib⟩

def fresh (w : World) := w.state.memory.heap.live.length

def enter (k : Key) (p : Site) (args : Pack) (buf : Cells) (w : World) : World :=
  let m := w.state.memory
  let heap := {m.heap with live := m.heap.live ++ [true]}
  let localMem := {m with heap, cells := (fresh w,buf)::m.cells}
  {w with state := ⟨localMem,w.state.events ++ [.enter p k (flat args)]⟩}

-- Target pushes the cells of each operand onto a reversed stack.
def push : Pack → Cells → Cells
  | [],acc => acc
  | x::xs,acc => push xs (x.cells.reverse ++ acc)

theorem pushed (xs acc) : (push xs acc).reverse = acc.reverse ++ flat xs := by
  induction xs generalizing acc with
  | nil => simp [push,flat]
  | cons x xs ih => simp [push,ih,flat]

def start (b : Bool) (k : Key) (p : Site) (h : Header) (xs : Pack) (w : World) : World :=
  let vs := values h xs
  enter k p xs (if b then (push vs []).reverse else flat vs) w

theorem initialized (k p h xs w) : start true k p h xs w = start false k p h xs w := by
  simp [start,pushed]

theorem newFrame (k p xs buf w) :
    let u := enter k p xs buf w
    fresh u = fresh w + 1 ∧ u.state.memory.heap.alive (fresh w) ∧
      cells u (fresh w) = buf ∧ w.state.memory.heap.alive (fresh w) = false := by
  simp [enter,fresh,VetGenerations.State.alive,cells,ThorSemantics.contents]

theorem outer (k p xs buf w i) (h : i < fresh w) :
    let u := enter k p xs buf w
    cells u i = cells w i ∧ u.state.memory.heap.alive i = w.state.memory.heap.alive i := by
  have neq := beq_eq_false_iff_ne.mpr (Nat.ne_of_lt h)
  simp [enter,cells,ThorSemantics.contents,List.lookup,neq,VetGenerations.State.alive,
    List.getElem?_append_left (show i < w.state.memory.heap.live.length from h)]

theorem positions (g i) (xs : Pack) :
    (offsets g i xs).length = xs.length := by
  induction xs generalizing i <;> simp_all [offsets]

-- Every argument, named result and temporary occupies its own interval,
-- even inside a recursive activation of the very same specialization.
theorem slot (g i pre x post) :
    (offsets g i (pre ++ x::post))[pre.length]? =
      some ⟨g,i+(flat pre).length,x.cells.length,true⟩ := by
  induction pre generalizing i with
  | nil => simp [offsets,flat]
  | cons y ys ih => simp [offsets,ih,flat,Nat.add_assoc]

theorem copied (k p xs pre) (x : Value) (post w) :
    let a : Area := ⟨fresh w,(flat pre).length,x.cells.length,true⟩
    ThorPlaceMemory.load (enter k p xs (flat (pre ++ x::post)) w) a = x.cells := by
  simp only [ThorPlaceMemory.load,(newFrame k p xs _ w).2.2.1]
  simp [flat]

def leave (g : Nat) (k : Key) (p : Site) (xs : Pack) (w : World) : World :=
  let m := w.state.memory
  let popped := {m with heap := m.heap.drop g}
  {w with state := ⟨popped,w.state.events ++ [.leave p k (flat xs).head?]⟩}

theorem retired (g k p xs w) : (leave g k p xs w).state.memory.heap.alive g = false := by
  simp [leave,VetGenerations.dropped,VetOwnership.retire]

theorem survive (g k p xs w) (a : Area) (h : a.root ≠ g) :
    let u := leave g k p xs w
    ThorPlaceMemory.current u a = ThorPlaceMemory.current w a ∧
      ThorPlaceMemory.load u a = ThorPlaceMemory.load w a := by
  simp [leave,ThorPlaceMemory.current,ThorPlaceMemory.load,cells,ThorSemantics.contents,
    VetGenerations.dropped,VetOwnership.retire,h]
  rfl

-- Code 4 is an observation boundary, distinct from a primitive that
-- actually diverges. Codes 5 and up are local status routes. A caller
-- must never intercept a callee's private status or loop labels.
def suspend (w : World) : Out World := .leave 4 w

def publish (g : Nat) (k : Key) (p : Site) (profile : Profile) (xs : Pack) (w : World) : Out World :=
  if xs.map Value.ty == profile.results then .ok (leave g k p xs w) xs
  else fault p .malformed w

def deliver (g : Nat) (k : Key) (p : Site) (profile : Profile) (r : Result) : Out World :=
  match r.exit with
  | .normal => publish g k p profile [] r.world
  | .send _ xs => publish g k p profile xs r.world
  | .pending _ | .abort 4 => suspend r.world
  | .diverged => .diverge r.world
  | .abort c => .leave (if c < 4 then c else 0) r.world
  | .promote _ | .jump .. => fault p .malformed r.world

theorem typed (g k p) (profile : Profile) (r) : Has profile.results (deliver g k p profile r) := by
  intro u xs ok
  unfold deliver at ok
  split at ok <;> try contradiction
  all_goals
    unfold publish at ok
    split at ok <;> try contradiction
    rename_i yes
    cases ok
    exact eq_of_beq yes

theorem forwarding (g k p) (profile : Profile) (q w) (xs : Pack) (h : xs.map Value.ty = profile.results) :
    deliver g k p profile ⟨.send q xs,w⟩ = .ok (leave g k p xs w) xs := by
  simp [deliver,publish,h]

end ThorInvokeFrame
