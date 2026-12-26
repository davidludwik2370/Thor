import ThorExprDelivery

/- Derive capture identities from source, including repeats and address operands.
   The external observer supplies neither slot numbers nor a capture list. -/
namespace ThorFrontUses
open ThorInput ThorExprScope ThorExprDelivery

abbrev Need := Ty × Nat
def needs : Term → List (Option Need)
  | .literal _ => [none]
  | .localRef i => [some (.int,i)]
  | .neg t | .call _ t => none :: needs t
  | .subscript i t => some (.slice,i) :: needs t
  | .replace _ i j => [none, some (.slice,i), some (.slice,j)]

def requirements (t : Term) := (needs t).filterMap id

theorem slots (t : Term) : (requirements t).map Prod.snd = free t := by
  induction t <;> simp_all [requirements,needs,free]

theorem count (t : Term) : (needs t).length = leaves t := by
  induction t <;> simp_all [needs,leaves,Nat.add_comm]

theorem typed {env sigs t} (h : Integer env sigs t) :
    ∀ n ∈ requirements t, visible env n.1 n.2 = true := by
  induction h <;> simp_all [requirements,needs]

-- Unlike an index in the node arena, slot numbers are local to the procedure.
-- This lookup replays the declaration stack, including any inner shadowing.
def select (env : Env) (n : Need) : Option (Nat × Nat) := do
  let x ← env.find? fun x => x.id == n.2 && x.ty == n.1 &&
    (resolve x.name env).any (·.id == n.2)
  return (x.id,x.position)

theorem found {env : Env} {n : Need} (h : visible env n.1 n.2 = true) :
    ∃ p, select env n = some (n.2,p) := by
  unfold visible at h
  unfold select
  cases eq : env.find? (fun x => x.id == n.2 && x.ty == n.1 &&
    (resolve x.name env).any (·.id == n.2)) with
  | none =>
    obtain ⟨x,hx,hp⟩ := List.any_eq_true.mp h
    exact False.elim (List.find?_eq_none.mp eq x hx hp)
  | some x =>
    have hit := List.find?_some eq
    simp only [Bool.and_eq_true,beq_iff_eq] at hit
    exact ⟨x.position,by simp [hit.1.1]⟩

def links (env : Env) (t : Term) := (requirements t).filterMap (select env)

theorem aligned {env : Env} (ns : List Need)
    (h : ∀ n ∈ ns, visible env n.1 n.2 = true) :
    (ns.filterMap (select env)).map Prod.fst = ns.map Prod.snd := by
  induction ns with
  | nil => rfl
  | cons a ns ih =>
    obtain ⟨p,hp⟩ := found (h a (by simp))
    have tail := ih fun n hn => h n (by simp [hn])
    simp [hp,tail]

theorem derived {native raw ps p e t}
    (read : derive native raw = some ps) (member : p ∈ ps) (present : e ∈ p.events)
    (operand : t ∈ operands e.op) :
    Bound t (links e.locals t) := by
  unfold Bound links
  rw [aligned _ (typed (operands_typed read member present t operand)), slots]

theorem captures {native raw ps p e t}
    (read : derive native raw = some ps) (member : p ∈ ps) (present : e ∈ p.events)
    (operand : t ∈ operands e.op) :
    (ThorExprNative.native (links e.locals t)).map Prod.fst = layout (free t) :=
  agreement (derived read member present operand)

end ThorFrontUses
