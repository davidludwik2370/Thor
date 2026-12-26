import ThorScalarOps

/- Core 8.3. The expression algebra works on packs, never on an implicit
   first result. The abstract state includes the observable event stream.
   A primitive can read or change that state, leave, or fail to return. -/
namespace ThorExpressions
open ThorFrontInfer (Ty)
open ThorLocalTyping (boolean Expr)
open ThorLocalEmission (Result)
open ThorComposition

abbrev Shape := List Ty
structure Value where
  ty : Ty
  cells : List Int
  deriving DecidableEq, Repr

def bit (b : Bool) : Value := ⟨boolean,[if b then 1 else 0]⟩
def truth (xs : List Value) := xs == [bit true]
abbrev Pack := List Value
abbrev Out (W : Type) := Result W Value
variable {W I J K L : Type}

structure Sig where
  args : Shape
  results : Shape
  deriving DecidableEq, Repr

def Has (ts : Shape) (out : Out W) : Prop :=
  ∀ w xs, out = .ok w xs → xs.map Value.ty = ts

structure Engine (W I : Type) where
  signatureOf : I → Sig
  run : I → Pack → W → Out W

structure Link (a : Engine W I) (b : Engine W J) (emit : I → J) : Prop where
  shape : ∀ i, b.signatureOf (emit i) = a.signatureOf i
  typed : ∀ i xs w, xs.map Value.ty = (a.signatureOf i).args →
    Has (a.signatureOf i).results (a.run i xs w)
  agrees : ∀ i xs w, b.run (emit i) xs w = a.run i xs w

def extend (a : Engine W I) (b : Engine W K) : Engine W (Sum I K) :=
  ⟨Sum.elim a.signatureOf b.signatureOf,Sum.elim a.run b.run⟩

theorem combine {a : Engine W I} {b : Engine W J} {c : Engine W K} {d : Engine W L}
    {f g} (x : Link a b f) (y : Link c d g) :
    Link (extend a c) (extend b d) (Sum.map f g) := by
  constructor
  · rintro (i|i)
    exact x.shape i
    exact y.shape i
  · rintro (i|i)
    exact x.typed i
    exact y.typed i
  · rintro (i|i)
    exact x.agrees i
    exact y.agrees i

-- On failure, either run the alternative or propagate the status to a
-- resolved handler. The handler distinguishes panic, return and loop exits
-- and receives the actual status, including any nonzero error payload.
abbrev Signal (W : Type) := Nat → Value → W → Nat × W
structure Test where
  status : Ty
  zeroIsSuccess : Bool
  escape : Option Nat := none
  deriving DecidableEq, Repr

def success (p : Test) (s : Value) :=
  s.ty == p.status && (s.cells.all (· == 0) == p.zeroIsSuccess)

def failed (signal : Signal W) (p : Test) (s : Value) (other : W → Out W) (w : W) : Out W :=
  match p.escape with
  | none => other w
  | some k => let (code,next) := signal k s w; .leave code next

inductive Source (I : Type) where
  | values (vs : Pack)
  | pair (left right : Source I)
  | apply (op : I) (args : Source I)
  | choose (guard yes no : Source I)
  | short (skipOn : Bool) (guard rhs : Source I)
  | recover (p : Test) (call other : Source I)
  deriving Repr

inductive Target (J : Type) where
  | push (rev : Pack)
  | gather (first second : Target J)
  | invoke (op : J) (args : Target J)
  | branch (guard yes no : Target J)
  | popStatus (p : Test) (producer fallback : Target J)
  deriving Repr

def lower (f : I → J) : Source I → Target J
  | .values vs => .push vs.reverse
  | .pair x y => .gather (lower f x) (lower f y)
  | .apply i a => .invoke (f i) (lower f a)
  | .choose g x y => .branch (lower f g) (lower f x) (lower f y)
  | .short true g y => .branch (lower f g) (.push [bit true]) (lower f y)
  | .short false g y => .branch (lower f g) (lower f y) (.push [bit false])
  | .recover p a b => .popStatus p (lower f a) (lower f b)

def next (out : Out W) (k : W → Pack → Out W) : Out W :=
  match out with
  | .ok w vs => k w vs
  | .leave n w => .leave n w
  | .diverge w => .diverge w

def evaluate (a : Engine W I) (sig : Signal W) : Source I → W → Out W
  | .values vs,w => .ok w vs
  | .pair x y,w => next (evaluate a sig x w) fun u xs =>
      next (evaluate a sig y u) fun v ys => .ok v (xs ++ ys)
  | .apply i e,w => next (evaluate a sig e w) fun u vs => a.run i vs u
  | .choose g x y,w => next (evaluate a sig g w) fun u vs =>
      if truth vs then evaluate a sig x u else evaluate a sig y u
  | .short b g y,w => next (evaluate a sig g w) fun u vs =>
      if truth vs == b then .ok u [bit b] else evaluate a sig y u
  | .recover p x y,w => next (evaluate a sig x w) fun u vs =>
      match vs.getLast? with
      | none => .leave 0 u
      | some s => if success p s then .ok u vs.dropLast else failed sig p s (evaluate a sig y) u

def execute (a : Engine W J) (sig : Signal W) : Target J → W → Out W
  | .push vs,w => .ok w vs.reverse
  | .gather x y,w => next (execute a sig x w) fun u xs =>
      next (execute a sig y u) fun v ys => .ok v (ys.reverse ++ xs.reverse).reverse
  | .invoke i e,w => next (execute a sig e w) fun u vs => a.run i vs u
  | .branch g x y,w => next (execute a sig g w) fun u vs =>
      (if truth vs then execute a sig x else execute a sig y) u
  | .popStatus p x y,w => next (execute a sig x w) fun u vs =>
      match vs.reverse with
      | [] => .leave 0 u
      | s::tail => if success p s then .ok u tail.reverse else failed sig p s (execute a sig y) u

variable {a : Engine W I} {b : Engine W J} {f : I → J}

theorem preserved (h : Link a b f) (sig : Signal W) (e : Source I) :
    execute b sig (lower f e) = evaluate a sig e := by
  induction e with
  | values => funext w; simp [lower,execute,evaluate]
  | pair x y ix iy => funext w; simp [lower,execute,evaluate,ix,iy]
  | apply i x ix => funext w; simp [lower,execute,evaluate,ix,h.agrees]
  | choose g x y ig ix iy =>
    funext w
    simp only [lower,execute,evaluate,ig]
    congr 1
    funext u vs
    split <;> simp [ix,iy]
  | short skip g x ig ix =>
    funext w
    cases skip <;> simp only [lower,execute,evaluate,ig] <;> congr 1 <;>
      funext u vs <;> cases ht : truth vs <;> simp [ix]
  | recover p x y ix iy =>
    funext w
    simp only [lower,execute,evaluate,ix,iy]
    congr 1
    funext u vs
    cases eq : vs.reverse with
    | nil =>
      have empty := congrArg List.reverse eq
      simp only [List.reverse_reverse,List.reverse_nil] at empty
      simp [empty]
    | cons s tail =>
      have last := congrArg List.reverse eq
      simp only [List.reverse_reverse,List.reverse_cons] at last
      simp [last]


inductive Well (s : I → Sig) : Source I → Shape → Prop where
  | values (xs) : Well s (.values xs) (xs.map Value.ty)
  | pair : Well s x ts → Well s y us → Well s (.pair x y) (ts ++ us)
  | apply (i) : Well s e (s i).args → Well s (.apply i e) (s i).results
  | choose : Well s g [boolean] → Well s x ts → Well s y ts → Well s (.choose g x y) ts
  | short (b : Bool) : Well s g [boolean] → Well s y [boolean] → Well s (.short b g y) [boolean]
  | recover (p : Test) : Well s x (ts ++ [p.status]) → Well s y ts → Well s (.recover p x y) ts

-- Validate the generated code independently of the source derivation.
def inspect (s : J → Sig) : Target J → Option Shape
  | .push vs => some (vs.reverse.map Value.ty)
  | .gather x y => do return (← inspect s x) ++ (← inspect s y)
  | .invoke j e => do
    guard ((← inspect s e) == (s j).args)
    return (s j).results
  | .branch g x y => do
    guard ((← inspect s g) == [boolean])
    let ts ← inspect s x
    guard ((← inspect s y) == ts)
    return ts
  | .popStatus p x y => do
    let ts ← inspect s y
    guard ((← inspect s x) == ts ++ [p.status])
    return ts

theorem inspected (h : Link a b f) {e ts} (ok : Well a.signatureOf e ts) :
    inspect b.signatureOf (lower f e) = some ts := by
  induction ok with
  | values => simp [inspect,lower]
  | pair _ _ ix iy => simp [inspect,lower,ix,iy]
  | apply _ _ ih => simp [inspect,lower,ih,h.shape,guard]
  | choose _ _ _ ig ix iy => simp [inspect,lower,ig,ix,iy,guard]
  | short skip _ _ ig iy => cases skip <;> simp [inspect,lower,ig,iy,bit,guard]
  | recover _ _ _ ix iy => simp [inspect,lower,ix,iy,guard]

theorem bindHas {r : Out W} {ts us} {k : W → Pack → Out W}
    (ok : Has ts r) (h : ∀ u xs, xs.map Value.ty = ts → Has us (k u xs)) : Has us (next r k) := by
  cases r with
  | ok w vs => exact h w vs (ok w vs rfl)
  | leave | diverge => simp [Has,next]

theorem okHas {ts xs} (w : W) (h : List.map Value.ty xs = ts) : Has ts (.ok w xs) := by
  intro _ _ eq
  cases eq
  exact h

theorem conforms (h : Link a b f) (sig : Signal W) {e ts} (ok : Well a.signatureOf e ts)
    (w : W) : Has ts (evaluate a sig e w) := by
  induction ok generalizing w with
  | values => exact okHas w rfl
  | pair _ _ ix iy =>
    apply bindHas (ix w)
    intro u xs hx
    apply bindHas (iy u)
    intro v ys hy
    exact okHas v (by simp [hx,hy])
  | apply i _ ih =>
    apply bindHas (ih w)
    exact fun u vs ok => h.typed i vs u ok
  | choose _ _ _ ig ix iy =>
    apply bindHas (ig w)
    intro u vs _
    split
    exact ix u
    exact iy u
  | short skip _ _ ig iy =>
    apply bindHas (ig w)
    intro u vs _
    split
    exact okHas u rfl
    exact iy u
  | recover p _ _ ix iy =>
    apply bindHas (ix w)
    intro u vs hv
    split
    · simp [Has]
    split
    · apply okHas
      rw [List.map_dropLast,hv,List.dropLast_concat]
    unfold failed
    split
    · exact iy u
    · simp [Has]

def domain (W : Type) : Domain W Value :=
  ⟨fun v t => v.ty = t,fun _ _ => True,fun _ => True⟩

theorem matchesPack {r : Out W} {ts} (h : Has ts r) : Matches (domain W) ts r := by
  cases r with
  | ok w vs =>
    rw [← h w vs rfl]
    clear h
    induction vs with
    | nil => exact .nil
    | cons x xs ih => exact .cons rfl ih
  | leave | diverge => trivial

def family (a : Engine W I) (b : Engine W J) (f : I → J) (sig : Signal W)
    (read : Expr → Option (Source I)) : Family W Value (Target J) where
  source e w := match read e with | some x => evaluate a sig x w | none => .leave 0 w
  emit e := (read e).map (lower f)
  inspect := inspect b.signatureOf
  execute := execute b sig

open ThorLocalTyping (Typed results)
open ThorLocalHistory (Inputs)

def Supports (s : I → Sig) (read : Expr → Option (Source I)) (i : Inputs) (flag : Bool)
    (e : Expr) : Prop :=
  ∃ x fact ts, read e = some x ∧ Typed i.ops i.scope e fact ∧
    results flag fact.meaning = some ts ∧ Well s x ts

theorem ready {read i flag e flows} (h : Link a b f) (sig : Signal W)
    (p : Supports a.signatureOf read i flag e)
    (access : ThorLocalAccess.sources i.layout i.scope i.store i.other e = some flows) :
    Ready (domain W) i flag (family a b f sig read) e := by
  obtain ⟨x,fact,ts,hx,ty,res,ok⟩ := p
  refine ⟨lower f x,fact,ts,flows,ty,res,access,by simp [family,hx],inspected h ok,?_,?_⟩
  · intro w
    simpa [family,hx] using matchesPack (conforms h sig ok w)
  · intro w
    simp [family,hx,preserved h]

end ThorExpressions
