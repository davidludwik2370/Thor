import HRoute

namespace Practical.Hardening.Specialize
set_option autoImplicit false

-- Ordered argument/result products include the empty product. Constructor
-- tags distinguish slices, arrays of a given size and other type constructors.
inductive Ty where
  | atom (id : Nat)
  | wrap (tag : Nat) (t : Ty)
  | pair (a b : Ty)
  deriving DecidableEq

inductive Pattern where
  | fixed (t : Ty)
  | slot (i : Nat)
  | wrap (tag : Nat) (p : Pattern)
  | pair (a b : Pattern)

abbrev Facts := List (Nat × Ty)
abbrev Sub := Nat → Ty

def subst (s : Sub) : Pattern → Ty
  | .fixed t => t
  | .slot i => s i
  | .wrap n p => .wrap n (subst s p)
  | .pair p q => .pair (subst s p) (subst s q)

def vars : Pattern → List Nat
  | .fixed _ => []
  | .slot i => [i]
  | .wrap _ p => vars p
  | .pair p q => vars p ++ vars q

def gather : Pattern → Ty → Option Facts
  | .fixed t, u => if t = u then some [] else none
  | .slot i, u => some [(i,u)]
  | .wrap n p, .wrap m u => if n = m then gather p u else none
  | .pair p q, .pair t u => do return (← gather p t) ++ (← gather q u)
  | _, _ => none

def agrees (f : Facts) (s : Sub) := ∀ a ∈ f, s a.1 = a.2

theorem collected {p t f} (h : gather p t = some f) :
    f.map Prod.fst = vars p ∧ ∀ s, agrees f s ↔ subst s p = t := by
  induction p generalizing t f with
  | fixed v =>
    simp [gather] at h
    obtain ⟨rfl,rfl⟩ := h
    simp [vars,agrees,subst]
  | slot i =>
    cases h
    simp [vars,agrees,subst]
  | wrap n p ih =>
    cases t <;> simp [gather] at h
    obtain ⟨rfl,e⟩ := h
    simpa [vars,subst] using ih e
  | pair p q ih ig =>
    cases t <;> simp [gather,Option.bind_eq_some_iff] at h
    obtain ⟨x,hx,y,hy,rfl⟩ := h
    obtain ⟨a,b⟩ := ih hx
    obtain ⟨c,d⟩ := ig hy
    refine ⟨by simp [vars,a,c],fun s => ?_⟩
    rw [subst,Ty.pair.injEq,← b,← d]
    simp only [agrees,List.forall_mem_append]

theorem attainable (s : Sub) (p : Pattern) : ∃ f, gather p (subst s p) = some f := by
  induction p with
  | fixed t | slot t => simp [gather,subst]
  | wrap n p ih => simpa [gather,subst] using ih
  | pair p q ih ig =>
    obtain ⟨_,h⟩ := ih
    obtain ⟨_,k⟩ := ig
    simp [gather,subst,h,k]

-- A provisional default is never admitted for a missing parameter. Every
-- slot must have a witness and every occurrence must agree with it.
def pick (f : Facts) (i : Nat) : Ty :=
  ((f.find? (fun a => a.1 == i)).map Prod.snd).getD (.atom 0)

theorem forced {s f i} (h : agrees f s) (m : i ∈ f.map Prod.fst) : pick f i = s i := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp m
  unfold pick
  cases eq : f.find? (fun b => b.1 == a.1) with
  | none => exact False.elim (by simpa using List.find?_eq_none.mp eq a ha)
  | some b =>
    have es : b.1 = a.1 := by simpa using List.find?_some eq
    exact (h b (List.mem_of_find?_eq_some eq)).symm.trans (congrArg s es)

structure Target where
  decl : Nat
  arity : Nat
  captured : Facts
  signature : Pattern

abbrev Key := Nat × List Ty

def solves (d : Target) (t : Ty) (k : Key) : Prop :=
  let ids := d.captured.map Prod.fst ++ vars d.signature
  (∀ i, i ∈ ids ↔ i < d.arity) ∧
    ∃ s, agrees d.captured s ∧ subst s d.signature = t ∧
      k = (d.decl, (List.range d.arity).map s)

def resolve (d : Target) (t : Ty) : Option Key :=
  match gather d.signature t with
  | none => none
  | some more =>
    let f := d.captured ++ more
    let ids := f.map Prod.fst
    let slots := List.range d.arity
    if ids.all (· < d.arity) && slots.all (· ∈ ids) && f.all (fun a => pick f a.1 = a.2)
      then some (d.decl, slots.map (pick f)) else none

theorem solve {d t k} : resolve d t = some k ↔ solves d t k := by
  unfold resolve solves
  cases g : gather d.signature t with
  | none =>
    simp only [reduceCtorEq,false_iff]
    rintro ⟨_,s,_,rfl,_⟩
    obtain ⟨_,h⟩ := attainable s d.signature
    rw [g] at h
    contradiction
  | some fs =>
    obtain ⟨ids,ok⟩ := collected g
    let f := d.captured ++ fs
    have m : f.map Prod.fst = d.captured.map Prod.fst ++ vars d.signature := by
      simp [f,ids]
    have joint (s) : agrees f s ↔ agrees d.captured s ∧ subst s d.signature = t := by
      rw [← ok]
      simp only [agrees,f,List.forall_mem_append]
    have pickIf (c : Prop) [Decidable c] (v : Key) :
        (if c then some v else none) = some k ↔ c ∧ v = k := by by_cases h : c <;> simp [h]
    simp only [pickIf,Bool.and_eq_true,
      List.all_eq_true,decide_eq_true_eq,List.mem_range,← m]
    constructor
    · rintro ⟨⟨⟨bound,full⟩,consistent⟩,rfl⟩
      exact ⟨fun i => ⟨bound i,full i⟩,pick f,(joint _).mp consistent |>.1,
        (joint _).mp consistent |>.2,rfl⟩
    · rintro ⟨cover,s,h,given,rfl⟩
      have a := (joint s).mpr ⟨h,given⟩
      refine ⟨⟨⟨fun i => (cover i).mp,fun i => (cover i).mpr⟩,?_⟩,?_⟩
      · exact fun b hb => (forced a (List.mem_map_of_mem hb)).trans (a b hb)
      · exact congrArg (Prod.mk d.decl) (List.map_congr_left fun i hi =>
          forced a ((cover i).mpr (List.mem_range.mp hi)))

theorem unique {d t a b} (x : solves d t a) (y : solves d t b) : a = b :=
  Option.some.inj (solve.mpr x |>.symm.trans (solve.mpr y))

end Practical.Hardening.Specialize
