import HostRust

/- Compare two source-level register representations. Private steps
   need only agree here, between definitions. The physical provider
   continues to owe only the visible behavior in Contracts.Rust. -/
namespace Production.Standard.Final.Binding.Effects
open Boundary Boundary.Contracts RustOps
set_option autoImplicit false

variable {a b : Machine} {R : a.State → b.State → Prop}

def Covers (a b : Machine) (rel : a.State → b.State → Prop) :=
  ∀ q r, rel q r → ∀ op, a.step q op → match op with
    | .next e t => ∃ u, rel t u ∧ b.step r (.next e u)
    | .exit n => b.step r (.exit n)
    | .fault why => b.step r (.fault why)
    | .undefined => b.step r .undefined

def Pair {α β : Type} (rel : α → β → Prop) : Option α → Option β → Prop
  | none, none => True
  | some q, some r => rel q r
  | _, _ => False

structure Match (a b : Machine) (rel : a.State → b.State → Prop) : Prop where
  visible : ∀ q r, rel q r → a.visible q = b.visible r
  forth : Covers a b rel
  back : Covers b a (fun r q => rel q r)
  required : ∀ q r, rel q r → ∀ xs ys raw, a.Path q xs raw → b.Path r ys raw →
    (∀ n, Pair rel (xs n) (ys n)) → (a.required q xs raw ↔ b.required r ys raw)

theorem Match.symm (h : Match a b R) : Match b a (fun r q => R q r) := by
  refine ⟨fun q r eq => (h.visible r q eq).symm, h.back, h.forth, ?_⟩
  intro r q eq ys xs raw py px pairs
  refine (h.required q r eq xs ys raw px py ?_).symm
  intro n
  have step := pairs n
  cases hx : xs n <;> cases hy : ys n <;> rw [hx,hy] at step <;> exact step

theorem Match.refl (m : Machine) : Match m m Eq := by
  have one : Covers m m Eq := by
    rintro q _ rfl op step
    cases op with
    | next e t => exact ⟨t,rfl,step⟩
    | _ => exact step
  refine ⟨fun _ _ eq => congrArg m.visible eq,one,?_,?_⟩
  · intro q r eq op step
    cases op with
    | next e t => exact ⟨t,rfl,by rwa [eq]⟩
    | _ => subst r; exact step
  · rintro q _ rfl xs ys raw _ _ pairs
    have eq : xs = ys := by
      funext n
      have pair := pairs n
      cases hx : xs n <;> cases hy : ys n <;> simp [hx,hy,Pair] at pair ⊢ <;> exact pair
    rw [eq]

private theorem progress (h : Covers a b R) {q r} (rel : R q r)
    (step : ∃ op, a.step q op) : ∃ op, b.step r op := by
  obtain ⟨op,hit⟩ := step
  have ok := h q r rel op hit
  cases op with
  | next e t =>
    obtain ⟨_,_,yes⟩ := ok
    exact ⟨_,yes⟩
  | _ => exact ⟨_,ok⟩

-- A path witness for a successful run cannot hide a dead end or an
-- undefined operation on a different branch.
theorem Match.defined (h : Match a b R) {q r} (rel : R q r) (yes : a.Defined q) :
    b.Defined r := by
  intro y seen
  have lift : ∃ x, a.Reach q x ∧ R x y := by
    induction seen with
    | initial => exact ⟨q,.initial,rel⟩
    | advance _ step ih =>
      obtain ⟨x,reach,pair⟩ := ih
      obtain ⟨t,rt,advance⟩ := h.back _ x pair _ step
      exact ⟨t,.advance reach advance,rt⟩
  obtain ⟨x,reach,pair⟩ := lift
  refine ⟨progress h.forth pair (yes x reach).1,?_⟩
  intro op step
  have ok := h.back y x pair op step
  cases op with
  | next e t =>
    obtain ⟨_,_,advance⟩ := ok
    have safe := (yes x reach).2 _ advance
    cases e with
    | none => rfl
    | some event => cases event <;> exact safe
  | _ => exact (yes x reach).2 _ ok

private def Edge (m : Machine) (start : Option m.State) (frame : Option Frame)
    (after : Option m.State) := match start with
  | none => frame = none ∧ after = none
  | some q => ∃ op, m.step q op ∧ m.emit q frame after op

private theorem move (h : Match a b R) {x y f z} (pair : Pair R x y)
    (edge : Edge a x f z) : ∃ u, Pair R z u ∧ Edge b y f u := by
  cases x with
  | none =>
    cases y with
    | some => cases pair
    | none =>
      obtain ⟨rfl,rfl⟩ := edge
      exact ⟨none,trivial,rfl,rfl⟩
  | some q =>
    cases y with
    | none => cases pair
    | some r =>
      obtain ⟨op,step,emit⟩ := edge
      have ok := h.forth q r pair op step
      have here := h.visible q r pair
      cases op with
      | undefined => cases emit
      | exit n =>
        obtain ⟨rfl,rfl⟩ := emit
        exact ⟨none,trivial,.exit n,ok,by simp [Machine.emit,Machine.frame,here]⟩
      | fault why =>
        obtain ⟨rfl,rfl⟩ := emit
        exact ⟨none,trivial,.fault why,ok,by simp [Machine.emit,Machine.frame,here]⟩
      | next e t =>
        obtain ⟨u,next,step'⟩ := ok
        obtain ⟨safe,rfl,rfl⟩ := emit
        refine ⟨some u,next,.next e u,step',?_,rfl,?_⟩
        · cases e with
          | none => rfl
          | some event => cases event <;> exact safe
        · cases e <;> simp [Machine.frame,here,h.visible t u next]

-- Choose one coherent infinite path. Separate witnesses for arbitrary
-- finite prefixes would be insufficient for visible infinite traces.
theorem Match.path (h : Match a b R) {q r} (rel : R q r) {xs raw}
    (src : a.Path q xs raw) :
    ∃ ys, b.Path r ys raw ∧ ∀ n, Pair R (xs n) (ys n) := by
  classical
  let S := fun n => {y : Option b.State // Pair R (xs n) y}
  let first : S 0 := ⟨some r,by rw [src.1]; exact rel⟩
  have one (n : Nat) (y : S n) : ∃ u : S (n+1), Edge b y.val (raw n) u.val := by
    obtain ⟨u,p,ok⟩ := move h y.property (show Edge a (xs n) (raw n) (xs (n+1)) from src.2 n)
    exact ⟨⟨u,p⟩,ok⟩
  let trace : ∀ n, S n := Nat.rec (motive := S) first fun n y => (one n y).choose
  exact ⟨fun n => (trace n).val,⟨rfl,fun n => (one n (trace n)).choose_spec⟩,
    fun n => (trace n).property⟩

theorem Match.behavior (h : Match a b R) {q r} (rel : R q r) :
    a.outcomes q = b.outcomes r := by
  have forward {m n : Machine} {P : m.State → n.State → Prop} (t : Match m n P)
      {x y} (xy : P x y) (out : Trace) :
      ((m.outcomes x).may out → (n.outcomes y).may out) ∧
      ((m.outcomes x).must out → (n.outcomes y).must out) := by
    constructor
    · rintro ⟨xs,raw,path,visible⟩
      obtain ⟨ys,run,_⟩ := t.path xy path
      exact ⟨ys,raw,run,visible⟩
    · rintro ⟨xs,raw,path,visible,needed⟩
      obtain ⟨ys,run,pairs⟩ := t.path xy path
      exact ⟨ys,raw,run,visible,(t.required x y xy xs ys raw path run pairs).mp needed⟩
  have may : (a.outcomes q).may = (b.outcomes r).may := funext fun t =>
    propext ⟨(forward h rel t).1,(forward h.symm rel t).1⟩
  have must : (a.outcomes q).must = (b.outcomes r).must := funext fun t =>
    propext ⟨(forward h rel t).2,(forward h.symm rel t).2⟩
  exact congr (congrArg (@Outcomes.mk Trace) may) must

end Production.Standard.Final.Binding.Effects
