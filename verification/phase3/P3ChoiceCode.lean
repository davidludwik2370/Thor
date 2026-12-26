import P3Flow

/- The source behavior allows an arbitrary continuation after the first
   undefined operation. The structured evaluator has only a Nat-valued
   choice per step. Show that a single choice suffices for every possible
   next event or final outcome, including its entire visible store.
   No parameter or oracle for the set of possible traces is required. -/
namespace Production.Standard.Flow.Choices
open PartC
set_option autoImplicit false

def pack (x y : Nat) := (x+y)*(x+y)+x

theorem pack_eq {a b c d} : pack a b = pack c d ↔ a = c ∧ b = d := by
  have gap (x y z t) (lt : x+y < z+t) : pack x y < pack z t := by
    have h := Nat.mul_le_mul lt lt
    rw [Nat.succ_mul,Nat.mul_succ] at h
    unfold pack
    omega
  constructor
  · intro eq
    have ac := gap a b c d
    have ca := gap c d a b
    have sum : a+b = c+d := by omega
    unfold pack at eq
    rw [sum] at eq
    omega
  · rintro ⟨rfl,rfl⟩; rfl

class Code (α : Type) where
  number : α → Nat
  unique : Function.Injective number

open Code
variable {α β : Type}

@[instance_reducible] def via [Code β] (view : α → β) (distinct : Function.Injective view) : Code α :=
  ⟨fun x => number (view x),fun _ _ h => distinct (unique h)⟩

instance : Code Nat := ⟨id,fun _ _ h => h⟩
instance : Code Char := via Char.toNat (fun _ _ h => Char.toNat_inj.mp h)

instance [Code α] [Code β] : Code (α × β) where
  number z := pack (number z.1) (number z.2)
  unique := by
    rintro ⟨a,b⟩ ⟨c,d⟩ eq
    obtain ⟨x,y⟩ := pack_eq.mp eq
    exact Prod.ext (unique x) (unique y)

def list [Code α] : List α → Nat
  | [] => 0
  | a::xs => pack (number a) (list xs) + 1

instance [Code α] : Code (List α) where
  number := list
  unique := by
    intro xs
    induction xs with
    | nil => rintro (_ | ⟨x,xs⟩) h <;> simp_all [list]
    | cons x xs ih =>
      rintro (_ | ⟨y,ys⟩) h
      · simp [list] at h
      simp only [list,Nat.succ.injEq,pack_eq] at h
      rw [unique h.1,ih h.2]

instance : Code Bool := via Bool.toNat (by intro a b; cases a <;> cases b <;> decide)
instance : Code Int := via (fun n : Int => (n.natAbs,decide (n < 0)))
  (by intro a b h; cases a <;> cases b <;> simp_all <;> omega)
instance : Code String := via String.toList (fun _ _ h => String.toList_inj.mp h)
instance : Code Ref := via (fun r => (r.object,r.generation,r.offset))
  (by intro a b; cases a; cases b; simp)
instance : Code Value := via (fun v => (v.ty,v.bits,v.references))
  (by intro a b; cases a; cases b; simp)
instance : Code Shared := via (fun s =>
    (s.objects,s.owners,s.loans,s.callbacks,s.pins,s.external))
  (by intro a b; cases a; cases b; simp)

def visible : Effect → Nat × Nat
  | .visible name args state => (0,number (name,args,state))
  | .call name args results => (1,number (name,args,results))
  | .release r => (2,number r)
  | .io port bytes => (3,number (port,bytes))
  | .worker id action refs => (4,number (id,action,refs))

@[simp] theorem same [Code α] {x y : α} : number x = number y ↔ x = y :=
  ⟨fun h => unique h,fun h => congrArg _ h⟩

instance : Code Effect := via visible
  (by intro a b; cases a <;> cases b <;> simp [visible])

def ending : Stop → Nat × Nat
  | .returned values => (0,number values)
  | .trapped origin why => (1,number (origin,why))
  | .failed reason => (2,number reason)
  | .exit status => (3,number status)

instance : Code Stop := via ending
  (by intro a b; cases a <;> cases b <;> simp [ending])

def order : Tick Unit → Nat
  | .advance none _ => 0
  | .advance (some event) _ => 2 * number event + 1
  | .halt why state => 2 * number (why,state) + 2

theorem distinguish : Function.Injective order := by
  rintro (⟨_|e,⟨⟩⟩ | ⟨s,h⟩) (⟨_|e',⟨⟩⟩ | ⟨s',h'⟩) eq <;> simp only [order] at eq
  all_goals first | rfl | omega | skip
  · have sameEvent : number e = number e' := by omega
    rw [unique sameEvent]
  · have sameOutcome : number (s,h) = number (s',h') := by omega
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (unique sameOutcome)
    rfl

noncomputable def decode (n : Nat) : Tick Unit := by
  classical
  exact if hit : ∃ t, order t = n then hit.choose else .advance none ()

theorem complete (t : Tick Unit) : decode (order t) = t := by
  unfold decode
  split
  · rename_i h
    exact distinguish h.choose_spec
  · rename_i h
    exact (h ⟨t,rfl⟩).elim

end Production.Standard.Flow.Choices
