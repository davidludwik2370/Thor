import ThorPlaceOps

/- Source destinations are collected in order. The target saves each
   address before evaluating the next and reverses its private stack
   exactly once. Neither interpreter fetches a variable binding again
   when committing the right hand side. -/
namespace ThorAssignments
open ThorExpressions ThorPlaceBounds ThorPlaceMemory
open ThorCompositionPilot (World)
open ThorFrontInfer (Ty)
open ThorTyped (Site)
open ThorLocalEmission (Result)
open ThorLocalTyping (Slot)
open ThorExpressionSlots (checked)
abbrev Word := ThorTyped.WordSize
abbrev Outcome := Out World
variable {I J E F : Type}

structure Destination (E : Type) where
  site : Site
  slot : Slot
  count : Nat
  address : Option E

structure Saved where
  site : Site
  slot : Slot
  target : Option Area
  deriving DecidableEq, Repr

def mapDest (g : E → F) (d : Destination E) : Destination F :=
  ⟨d.site,d.slot,d.count,d.address.map g⟩

def blank (d : Destination E) : Saved := ⟨d.site,d.slot,none⟩

def pin (d : Destination E) (vs : Pack) : Option Saved := do
  let [v] := vs | none
  guard (v.ty == ThorPlaceOps.ptr d.slot.2 && d.slot.1.1 != "_")
  let a ← location v
  guard (a.writable && a.count == d.count)
  return ⟨d.site,d.slot,some a⟩

theorem pinSame (g : E → F) (d : Destination E) (vs) : pin (mapDest g d) vs = pin d vs := rfl

abbrev Gather := Result World Saved

def reject (p : Site) (w : World) : Gather :=
  .leave 1 {w with exit := some (.stopped p .malformed)}

def prepend (d : Saved) : Gather → Gather
  | .ok w ds => .ok w (d::ds)
  | .leave k w => .leave k w
  | .diverge w => .diverge w

def collect (ev : E → World → Outcome) : List (Destination E) → World → Gather
  | [],w => .ok w []
  | d::ds,w =>
    match d.address with
    | none => if d.slot.1.1 == "_" then prepend (blank d) (collect ev ds w) else reject d.site w
    | some e =>
      match ev e w with
      | .ok u vs => match pin d vs with
        | some a => prepend a (collect ev ds u)
        | none => reject d.site u
      | .leave k u => .leave k u
      | .diverge u => .diverge u

def save (ev : E → World → Outcome) :
    List (Destination E) → World → List Saved → Gather
  | [],w,acc => .ok w acc.reverse
  | d::ds,w,acc =>
    match d.address with
    | none =>
      if d.slot.1.1 == "_" then save ev ds w (blank d::acc) else reject d.site w
    | some e =>
      match ev e w with
      | .ok u vs => match pin d vs with
        | some a => save ev ds u (a::acc)
        | none => reject d.site u
      | .leave k u => .leave k u
      | .diverge u => .diverge u

def restore (acc : List Saved) : Gather → Gather
  | .ok w ds => .ok w (acc.reverse ++ ds)
  | .leave k w => .leave k w
  | .diverge w => .diverge w

theorem push (acc a r) : restore (a::acc) r = restore acc (prepend a r) := by
  cases r <;> simp [restore,prepend]

theorem saved {ev : E → World → Outcome} {run : F → World → Outcome} {g : E → F}
    (same : ∀ e, run (g e) = ev e) (ds w acc) :
    save run (ds.map (mapDest g)) w acc = restore acc (collect ev ds w) := by
  induction ds generalizing w acc with
  | nil => simp [collect,save,restore]
  | cons d ds ih =>
    cases addr : d.address with
    | none =>
      simp only [List.map_cons,save,collect,mapDest,addr,Option.map_none]
      split
      · exact (ih _ _).trans (push ..)
      · rfl
    | some e =>
      simp only [List.map_cons,save,collect,mapDest,addr,Option.map_some,same]
      cases ev e w with
      | ok u xs =>
        change (match pin d xs with
          | some a => save run (ds.map (mapDest g)) u (a::acc)
          | none => reject d.site u) = _
        simp only
        cases pin d xs
        · rfl
        · exact (ih _ _).trans (push ..)
      | leave | diverge => rfl

theorem order {ev : E → World → Outcome} {run : F → World → Outcome} {g : E → F}
    (same : ∀ e, run (g e) = ev e) (ds w) :
    save run (ds.map (mapDest g)) w [] = collect ev ds w := by
  rw [saved same]
  cases collect ev ds w <;> rfl

def store (b : Bool) (s : Saved) (x : Value) (w : World) : Outcome :=
  if s.slot.2 != x.ty then fault s.site .malformed w
  else match s.target with
    | none => .ok w []
    | some a => write b s.site a x.cells w

theorem storeSame (s x w) : store true s x w = store false s x w := by
  simp only [store,writeSame]

-- A normal exit from a single store advances the commit. An abrupt one
-- keeps the already visible prefix, including its events.
def commit (p : Site) : List Saved → Pack → World → Outcome
  | [],[],w => .ok w []
  | d::ds,x::xs,w => next (store false d x w) fun u _ => commit p ds xs u
  | _,_,w => fault p .malformed w

def writesAt : List (Saved × Value) → World → Outcome
  | [],w => .ok w []
  | (d,x)::ds,w =>
    match store true d x w with
    | .ok u _ => writesAt ds u
    | .leave k u => .leave k u
    | .diverge u => .diverge u

theorem zipped (p ds xs w) (eq : List.length ds = List.length xs) :
    writesAt (ds.zip xs) w = commit p ds xs w := by
  induction ds generalizing xs w with
  | nil => cases xs <;> simp_all [commit,writesAt]
  | cons d ds ih =>
    cases xs with
    | nil => simp at eq
    | cons x xs =>
      simp only [List.zip_cons_cons,writesAt,commit,storeSame]
      cases store false d x w with
      | ok => exact ih _ _ (Nat.succ.inj eq)
      | leave | diverge => rfl

theorem failedStore (p d ds x xs w err u)
    (bad : store false d x w = .leave err u) :
    commit p (d::ds) (x::xs) w = .leave err u := by simp [commit,bad,next]

theorem partialFailure (p d e ds x y xs w v u err)
    (first : store false d x w = .ok v [])
    (bad : store false e y v = .leave err u) :
    commit p (d::e::ds) (x::y::xs) w = .leave err u := by simp [commit,first,bad,next]

-- No rollback and no execution of the suffix after a failing store.
-- This version quantifies over an arbitrary number of preceding writes.
theorem prefixCommit {p ds xs w v}
    (done : commit p ds xs w = .ok v []) (more rest) :
    commit p (ds ++ more) (xs ++ rest) w = commit p more rest v := by
  induction ds generalizing xs w with
  | nil =>
    cases xs with
    | nil => simp [commit] at done; subst v; rfl
    | cons => contradiction
  | cons d ds ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      simp only [List.cons_append,commit] at done ⊢
      cases out : store false d x w with
      | ok u vs =>
        rw [out] at done
        exact ih done
      | leave | diverge => rw [out] at done; contradiction

theorem prefixFailure {p ds xs w v}
    (done : commit p ds xs w = .ok v []) {d x err u}
    (bad : store false d x v = .leave err u) (more rest) :
    commit p (ds ++ d::more) (xs ++ x::rest) w = .leave err u := by
  rw [prefixCommit done, failedStore _ _ _ _ _ _ _ _ bad]

def sourceStores (p : Site) (word : Word) (ds : List Saved) (vs : Pack) (w : World) :=
  match checked false word (ds.map Saved.slot) vs with
  | none => fault p .malformed w
  | some xs => commit p ds xs w

def targetStores (p : Site) (word : Word) (ds : List Saved) (vs : Pack) (w : World) :=
  match checked true word (ds.map Saved.slot) vs with
  | none => fault p .malformed w
  | some xs => if ds.length = xs.length then writesAt (ds.zip xs) w else fault p .malformed w

theorem checkedCount {word ds vs xs}
    (ok : checked false word ds vs = some xs) : ds.length = xs.length := by
  obtain ⟨out,n⟩ := ThorExpressionSlots.noFallback ok (fun t => ⟨t,[]⟩) false
  rw [← out]
  simp [n]

theorem storesSame (p word ds vs w) :
    targetStores p word ds vs w = sourceStores p word ds vs w := by
  unfold targetStores sourceStores
  rw [ThorExpressionSlots.sameCheck]
  split
  · rfl
  · rename_i xs h
    have n : ds.length = xs.length := by simpa using checkedCount h
    rw [ite_eq_left n,zipped p ds xs w n]

structure Assignment (E : Type) where
  site : Site
  dst : List (Destination E)
  rhs : E

def emit (g : E → F) (a : Assignment E) : Assignment F :=
  ⟨a.site,a.dst.map (mapDest g),g a.rhs⟩

def source (ev : E → World → Outcome) (word : Word) (a : Assignment E) (w : World) : Outcome :=
  match collect ev a.dst w with
  | .ok u ds => next (ev a.rhs u) fun v xs => sourceStores a.site word ds xs v
  | .leave k u => .leave k u
  | .diverge u => .diverge u

def target (run : E → World → Outcome) (word : Word) (a : Assignment E) (w : World) : Outcome :=
  match save run a.dst w [] with
  | .ok u ds =>
    match run a.rhs u with
    | .ok v xs => targetStores a.site word ds xs v
    | .leave k v => .leave k v
    | .diverge v => .diverge v
  | .leave k u => .leave k u
  | .diverge u => .diverge u

theorem assignment {ev : E → World → Outcome} {run : F → World → Outcome} {g : E → F}
    (same : ∀ e, run (g e) = ev e) (word a w) :
    target run word (emit g a) w = source ev word a w := by
  simp only [target,emit,source,order same,same,storesSame]
  cases collect ev a.dst w with
  | ok u ds => simp only; cases ev a.rhs u <;> rfl
  | leave | diverge => rfl

theorem cancelled {ev : E → World → Outcome} {run : F → World → Outcome} {g : E → F}
    (same : ∀ e, run (g e) = ev e) (word a w u ds err v)
    (left : collect ev a.dst w = .ok u ds) (exit : ev a.rhs u = .leave err v) :
    target run word (emit g a) w = .leave err v := by
  rw [assignment same]; simp [source,left,exit,next]

end ThorAssignments
