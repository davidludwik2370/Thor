import ThorPlaceMemory

/- Expression-family extension. A raw pointer, field selection or
   sequence element yields a saved identity. Reading that identity
   separately is essential when a later argument mutates its contents. -/
namespace ThorPlaceOps
open ThorPlaceBounds ThorPlaceMemory ThorExpressions
open ThorCompositionPilot (World)
open ThorFrontInfer (Ty)
open ThorTyped (Config Site Fault)
open ThorIndexStorage (Width)

def ptr (t : Ty) := Ty.wrap "^" t

structure Sequence where
  base : Ty
  element : Ty
  stride : Nat
  deriving DecidableEq, Repr

inductive Op where
  | variable (t : Ty) (a : Area)
  | deref (t : Ty)
  | select (owner t : Ty) (offset count : Nat)
  | array (s : Sequence) (count : Nat)
  | element (s : Sequence) (k : Ty)
  | range (s : Sequence) (out : Ty) (lo hi : Option Ty)
  | packed (s : Sequence) (count : Option Nat) (k : Ty)
  | substring (src out : Ty) (lo hi : Option Ty)
  deriving DecidableEq, Repr

structure At where
  site : Site
  op : Op
  deriving DecidableEq, Repr

def argTypes : Op → Shape
  | .variable .. => []
  | .deref t => [ptr t]
  | .select t .. => [ptr t]
  | .array s _ => [ptr s.base]
  | .element s k | .packed s _ k => [s.base,k]
  | .substring t _ lo hi => [t] ++ lo.toList ++ hi.toList
  | .range s _ lo hi => [s.base] ++ lo.toList ++ hi.toList

def resultType : Op → Ty
  | .variable t _ | .select _ t .. => ptr t
  | .deref t => t
  | .array s _ => s.base
  | .element s _ => ptr s.element
  | .range _ out .. | .substring _ out .. => out
  | .packed s .. => s.element

def sig (i : At) : Sig := ⟨argTypes i.op,[resultType i.op]⟩

def boundsFault (c : Config) : Fault := if c.checked then .bounds else .undefinedAccess

abbrev Answer := Except Fault Cells

def saved (w : World) (t : Ty) (a : Area) : Answer :=
  if current w a then .ok (pointer (ptr t) a).cells else .error .undefinedAccess

def view (w : World) (t : Ty) (v : Frame) : Answer :=
  if current w ⟨v.root,v.first,v.length*v.stride,v.writable⟩
  then .ok (encode t v).cells else .error .undefinedAccess

def ends (c : Config) : Option Ty → Option Ty → Pack → Option (Option Width × Option Width)
  | none,none,[] => some (none,none)
  | some _,none,[l] => do return (some (← key c l),none)
  | none,some _,[h] => do return (none,some (← key c h))
  | some _,some _,[l,h] => do return (some (← key c l),some (← key c h))
  | _,_,_ => none

-- Packed arrays and string bytes are already snapshots. They can be
-- projected without fabricating a writable address or a heap generation.
-- A string always uses one byte per element, including partial UTF-8.
def packedRead (b : Bool) (c : Config) (s : Sequence) (count : Option Nat)
    (v k : Value) : Answer :=
  let n := count.getD v.cells.length
  if (count.isNone && s.stride != 1) || v.cells.length != n*s.stride || !decide (fits c n)
    then .error .malformed
  else match key c k with
    | none => .error .malformed
    | some j => match index b c ⟨0,0,n,s.stride,false⟩ j with
      | none => .error (boundsFault c)
      | some a => .ok ((v.cells.drop a.first).take a.count)

def substring (b : Bool) (c : Config) (v : Value) (lo hi : Option Ty) (ks : Pack) : Answer :=
  if ¬ fits c v.cells.length then .error .malformed
  else match ends c lo hi ks with
    | none => .error .malformed
    | some (l,h) => match slice b c ⟨0,0,v.cells.length,1,false⟩ l h with
      | none => .error (boundsFault c)
      | some u => .ok ((v.cells.drop u.first).take u.length)

theorem bytes (c : Config) (str byte : Ty) (v k : Value) (j : Width) (i : Nat)
    (size : fits c v.cells.length) (arg : key c k = some j)
    (norm : bound false c v.cells.length j = some i) (ok : i < v.cells.length) :
    packedRead true c ⟨str,byte,1⟩ none v k = .ok [v.cells[i]] := by
  simp [packedRead,size,arg,boundSame,index,norm,ok]
  rw [List.drop_eq_getElem_cons ok]
  rfl

-- Evaluate all supplied bounds before testing either endpoint. In
-- particular we never fetch the current header again after a bound.
def operate (b : Bool) (c : Config) (w : World) : Op → Pack → Answer
  | .variable t a,[] => saved w t a
  | .packed s n _,[v,k] => packedRead b c s n v k
  | .substring _ _ lo hi,v::ks => substring b c v lo hi ks
  | .deref _,[v] =>
    match location v with
    | some a => if current w a then .ok (load w a) else .error .undefinedAccess
    | none => .error .malformed
  | .select _ t off count,[v] =>
    match (location v).bind (fun a => field a off count) with
    | some a => saved w t a
    | none => .error .malformed
  | .array s n,[v] =>
    match location v with
    | some a => if a.count == n*s.stride && decide (fits c n)
      then view w s.base ⟨a.root,a.first,n,s.stride,a.writable⟩ else .error .malformed
    | none => .error .malformed
  | .element s _,[v,k] =>
    match decode v,key c k with
    | some f,some j =>
      if f.stride != s.stride || !decide (fits c f.length) then .error .malformed
      else match index b c f j with
        | none => .error (boundsFault c)
        | some a => saved w s.element a
    | _,_ => .error .malformed
  | .range s t l h,v::ks =>
    match decode v,ends c l h ks with
    | some f,some (lo,hi) =>
      if f.stride != s.stride || !decide (fits c f.length) then .error .malformed
      else match slice b c f lo hi with
        | none => .error (boundsFault c)
        | some u => view w t u
    | _,_ => .error .malformed
  | _,_ => .error .malformed

theorem same (c w op args) : operate true c w op args = operate false c w op args := by
  unfold operate
  split <;> simp only [indexSame,sliceSame,packedRead,substring]

def finish (p : Site) (w : World) (t : Ty) : Answer → Out World
  | .ok xs => .ok w [⟨t,xs⟩]
  | .error f => fault p f w

theorem typed (p w t out) : Has [t] (finish p w t out) := by
  intro u vs h
  cases out <;> simp only [finish,fault] at h <;> cases h
  rfl

def engine (b : Bool) (c : Config) : Engine World At where
  signatureOf := sig
  run i vs w := finish i.site w (resultType i.op) (operate b c w i.op vs)

theorem linked (c) : Link (engine false c) (engine true c) id :=
  ⟨fun _ => rfl,fun _ _ _ _ => typed _ _ _ _,fun _ _ _ => by simp [engine,same]⟩

-- No precondition about the value of the bound, or its effects.
variable {I J : Type} {a : Engine World I} {b : Engine World J} {f : I → J}

theorem addPlaces (h : Link a b f) (c) :
    Link (extend a (engine false c)) (extend b (engine true c)) (Sum.map f id) :=
  combine h (linked c)

abbrev Term (I : Type) := Source (Sum I At)
def op (p : Site) (k : Op) (args : Term I) : Term I := .apply (.inr ⟨p,k⟩) args
def localAt (p : Site) (t : Ty) (a : Area) : Term I := op p (.variable t a) (.values [])
def readAt (p : Site) (t : Ty) (x : Term I) := op p (.deref t) x
def atIndex (p : Site) (s : Sequence) (t : Ty) (base sub : Term I) :=
  op p (.element s t) (.pair base sub)

def opt (arg : Option (Ty × Term I)) : Term I :=
  match arg with | some (_,x) => x | none => .values []

def subview (p : Site) (s : Sequence) (out : Ty) (base : Term I)
    (l h : Option (Ty × Term I)) :=
  op p (.range s out (l.map Prod.fst) (h.map Prod.fst)) (.pair base (.pair (opt l) (opt h)))

-- Open the actual target execution up to the primitive. These equations
-- identify the precise state at which each input runs. They require
-- neither well-typed results nor successful evaluations.
theorem indexOrder (h : Link a b f) (c signal p s t base sub w) :
    let e := extend a (engine false c)
    execute (extend b (engine true c)) signal (lower (Sum.map f id) (atIndex p s t base sub)) w =
      next (evaluate e signal base w) fun u vs =>
      next (evaluate e signal sub u) fun v ks =>
        (engine false c).run ⟨p,.element s t⟩ (vs ++ ks) v := by
  dsimp only
  rw [preserved (addPlaces h c)]
  simp only [atIndex,op,evaluate]
  cases evaluate (extend a (engine false c)) signal base w <;> try rfl
  rename_i u vs
  simp only [next]
  cases evaluate (extend a (engine false c)) signal sub u <;> rfl

theorem sliceOrder (h : Link a b f) (c signal p s out base l r w) :
    let e := extend a (engine false c)
    execute (extend b (engine true c)) signal (lower (Sum.map f id) (subview p s out base l r)) w =
      next (evaluate e signal base w) fun u vs =>
      next (evaluate e signal (opt l) u) fun v ls =>
      next (evaluate e signal (opt r) v) fun z rs =>
        (engine false c).run ⟨p,.range s out (l.map Prod.fst) (r.map Prod.fst)⟩
          (vs ++ (ls ++ rs)) z := by
  dsimp only
  rw [preserved (addPlaces h c)]
  simp only [subview,op,evaluate]
  cases evaluate (extend a (engine false c)) signal base w <;> try rfl
  rename_i u vs
  simp only [next]
  cases evaluate (extend a (engine false c)) signal (opt l) u <;> try rfl
  rename_i v ls
  simp only
  cases evaluate (extend a (engine false c)) signal (opt r) v <;> rfl

end ThorPlaceOps
