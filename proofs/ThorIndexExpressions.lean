import ThorIndexProgram
import ThorIndexBridge

/- Two interpreters for typed subscripts, with an explicit target register
   schedule. No termination assumption on base, bounds, RHSs or continuations.
   The view argument represents the storage selected by the enclosing context. -/
namespace ThorIndexExpressions
open ThorSemantics ThorEvaluation ThorIndexProgram
open ThorIndex (Work Outcome after lift)
open ThorTranslation (widen nativeLocation nativeSlice)

theorem installed : (include_str "../rust/src/index_policy.rs") = rust := by
  decide +kernel

inductive Expr : Type → Type 1 where
  | leaf {α : Type} (w : Work α) : Expr α
  | next {α β : Type} (x : Expr α) (k : α → Expr β) : Expr β
  | read (mode : Bounds) (base : Expr View) (index : Expr Int) : Expr Int
  | address (mode : Bounds) (base : Expr View) (index : Expr Int) : Expr Place
  | range (mode : Bounds) (base : Expr View) (low high : Bool)
      (left right : Expr Int) : Expr View

def optional (present : Bool) (a : Work Int) (d : Int) : Work Int :=
  if present then a else lift (done d)

def source : Expr α → Work α
  | .leaf a => a
  | .next a k => after (source a) fun x => source (k x)
  | .read m b i => after (source b) fun v => after (source i) fun x =>
      lift (guardBounds m (ThorIndex.sourceRead v x))
  | .address m b i => after (source b) fun v => after (source i) fun x =>
      lift (guardBounds m (ThorSemantics.bind (locate v x true) (pin v)))
  | .range m b l h i j => after (source b) fun v =>
      after (optional l (source i) 0) fun x =>
      after (optional h (source j) v.size) fun y =>
      lift (guardBounds m (project v x y))

def registers (a b : Work Int) (k : Int → Int → Work α) :
    List Slot → Int → Int → Work α
  | [], x, y => k x y
  | .low :: rest, _, y => after a fun x => registers a b k rest x y
  | .high :: rest, x, _ => after b fun y => registers a b k rest x y

def execute (base : Work View) (order : List Slot) (a b : Work Int)
    (k : View → Int → Int → Work α) : Work α :=
  after base fun v => registers a b (k v) order 0 v.size

def unused : Work Int := lift (stop .rejected)

def target : Expr α → Work α
  | .leaf a => a
  | .next a k => after (target a) fun x => target (k x)
  | .read m b i => execute (target b) (operands true false) (target i) unused fun v x _ =>
      lift (guardBounds m (ThorIndex.targetRead v x))
  | .address m b i => execute (target b) (operands true false) (target i) unused fun v x _ =>
      lift (guardBounds m (ThorSemantics.bind (nativeLocation v (widen v.size x) true) (pin v)))
  | .range m b l h i j => execute (target b) (operands l h) (target i) (target j) fun v x y =>
      lift (guardBounds m (nativeSlice v (widen v.size x) (widen v.size y)))

theorem endpoints (l h : Bool) (a b : Work Int) (n : Nat)
    (k : Int → Int → Work α) :
    registers a b k (operands l h) 0 n =
    after (optional l a 0) (fun x => after (optional h b n) (k x)) := by
  cases l <;> cases h <;> rfl

theorem preserves (e : Expr α) : target e = source e := by
  induction e with
  | leaf => rfl
  | next a k ha hk => simp only [target,source,ha,hk]
  | read m b i hb hi =>
    simp only [target,source,execute,hb,hi,ThorIndex.element]
    rfl
  | address m b i hb hi =>
    simp only [target,source,execute,hb,hi,ThorTranslation.location]
    rfl
  | range m b l h i j hb hi hj =>
    simp only [target,source,execute,hb,hi,hj,endpoints,ThorTranslation.slicing]

def gather (eval : Expr α → Work α) : List (Expr α) → Work (List α)
  | [] => lift (done [])
  | x::xs => after (eval x) fun y => after (gather eval xs) fun ys => lift (done (y::ys))

def assignment (left : List (Expr Place)) (right : List (Expr Int)) : Work Unit :=
  after (gather source left) fun ps => after (gather source right) fun xs => lift (stores ps xs)

def saveAll (es : List (Expr α)) (k : List α → Work Unit) : Work Unit :=
  match es with
  | [] => k []
  | x::xs => after (target x) fun y => saveAll xs fun ys => k (y::ys)

theorem saved (es : List (Expr α)) (k : List α → Work Unit) :
    saveAll es k = after (gather source es) k := by
  induction es generalizing k with
  | nil => rfl
  | cons x xs ih =>
    rw [saveAll, preserves, gather]
    funext s
    simp only [after]
    cases source x s with
    | value y t =>
      simp only [ih]
      simp only [after]
      cases gather source xs t <;> rfl
    | _ => rfl

theorem writes (left : List (Expr Place)) (right : List (Expr Int)) :
    (saveAll left fun ps => saveAll right fun xs => lift (writeList ps xs)) =
    assignment left right := by
  simp only [saved, written, assignment]

/-- A chain of successful subviews never widens permission or extent. -/
inductive Chain : View → View → Prop where
  | same (v : View) : Chain v v
  | more {v w u : View} {l h : Int} {s t : World} (prev : Chain v w)
      (ok : project w l h s = (.ok u,t)) : Chain v u

theorem nested (v w : View) (c : Chain v w) :
    w.header.root = v.header.root ∧ w.writable = v.writable ∧
    v.base ≤ w.base ∧ w.base + w.size ≤ v.base + v.size := by
  induction c with
  | same => simp
  | more _ ok ih =>
    obtain ⟨r,_,p,l,h⟩ := subview _ _ _ _ _ _ ok
    exact ⟨r.trans ih.1,p.trans ih.2.1, Nat.le_trans ih.2.2.1 l,Nat.le_trans h ih.2.2.2⟩

end ThorIndexExpressions
