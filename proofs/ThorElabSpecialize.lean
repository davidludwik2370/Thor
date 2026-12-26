import ThorElabRank

/- A registry is append-only. Logical addresses are local to one image.
   Distinguish the declaration, its enclosing instantiation, the canonical
   arguments (including compile-time values), ABI and static captures. No
   term in the address calculation uses a generated name or a digest. -/
namespace ThorElabSpecialize
open ThorFrontInfer (Ty Bindings)
open ThorTyped (Key)
open ThorElabRank (Choice Applicable)
open ThorInvokePlan (Profile handle decode)
set_option maxHeartbeats 2000000

structure Effects where
  pureFn : Bool := false
  convention : Nat := 0
  contract : Nat := 0
  captures : List ThorInvokePlan.Capture := []
  deriving DecidableEq, Repr

def profile (e : Effects) (c : Choice) : Profile :=
  ⟨c.inputs,c.outputs,e.pureFn,e.convention,e.contract,e.captures⟩

structure Spec where
  origin : Key
  params : Bindings
  statics : List (Nat × Key)
  abi : Profile
  deriving DecidableEq, Repr

def specialize (e : Effects) (known : List (Nat × Key)) (c : Choice) : Spec :=
  ⟨c.decl.origin,c.env.reverse,known,profile e c⟩

theorem parameters {ex args d c} (valid : Applicable ex args d c) (e known) :
    (specialize e known c).params.map Prod.fst = d.parameters.map ThorElabGeneric.Param.name := by
  simp [specialize,ThorElabGeneric.prefixBindings valid.parameters]

abbrev Registry := List Spec
def atIndex (s : Spec) (i : Nat) : Key := ⟨s.origin.packageId,s.origin.declaration,i⟩
def address (r : Registry) (s : Spec) : Option Key :=
  if s ∈ r then some (atIndex s (r.idxOf s)) else none

def entry (r : Registry) (k : Key) : Option Spec := do
  let s ← r[k.specialization]?
  guard (atIndex s k.specialization == k)
  return s

theorem registered {r s k} : address r s = some k ↔ s ∈ r ∧ atIndex s (r.idxOf s) = k := by
  by_cases h : s ∈ r <;> simp [address,h]

theorem resolves {r s k} (h : address r s = some k) : entry r k = some s := by
  obtain ⟨mem,rfl⟩ := registered.mp h
  have found : r[r.idxOf s]? = some s :=
    List.getElem?_eq_some_iff.mpr ⟨_,List.getElem_idxOf (List.idxOf_lt_length_iff.mpr mem)⟩
  simp [entry,atIndex,found,guard]

theorem injective {r s t k} (x : address r s = some k) (y : address r t = some k) : s = t :=
  Option.some.inj ((resolves x).symm.trans (resolves y))

theorem appendIndex {s : Spec} {r : Registry} (h : s ∈ r) (more : Registry) :
    (r ++ more).idxOf s = r.idxOf s := by
  induction r with
  | nil => simp at h
  | cons a r ih =>
    by_cases eq : a = s
    · subst a; simp
    · have mem : s ∈ r := (List.mem_cons.mp h).resolve_left (Ne.symm eq)
      simp [List.idxOf_cons,eq,ih mem]

theorem stable {r s k} (h : address r s = some k) (more) : address (r ++ more) s = some k := by
  obtain ⟨mem,rfl⟩ := registered.mp h
  simp [address,mem,appendIndex mem]

theorem callback {r s k} (h : address r s = some k) (ty) :
    (decode ty (handle ty k) >>= entry r) = some s := by
  rw [ThorInvokePlan.identity]; exact resolves h

-- The symbol map is keyed by the original declaration identity. The
-- link spelling can change even for two views of one type.
structure Symbol where
  source : String
  generated : String
  deriving Repr, DecidableEq

abbrev Symbols := List (Key × Symbol)
def reflect (syms : Symbols) (s : Spec) :=
  (syms.lookup s.origin).map fun n => (n.source,s.params)
def reflectAt (syms : Symbols) (r : Registry) (k : Key) : Option (String × Bindings) := do
  let s ← entry r k
  let name ← (syms.map fun x => (x.1,x.2.source)).lookup s.origin
  return (name,s.params)

theorem original (syms : Symbols) (k : Key) :
    (syms.map fun x => (x.1,x.2.source)).lookup k =
      (syms.lookup k).map Symbol.source := by
  induction syms with
  | nil => rfl
  | cons x xs ih =>
    by_cases eq : k = x.1
    · simp [List.lookup,eq]
    · simp [List.lookup,beq_eq_false_iff_ne.mpr eq,ih]

theorem reflected {r s k} (h : address r s = some k) (syms) :
    reflectAt syms r k = reflect syms s := by
  simp [reflectAt,resolves h,original,reflect]
  cases syms.lookup s.origin <;> rfl

end ThorElabSpecialize
