import ThorInvokePilot
import ThorFrontWhere
import ThorFrontDispatch

/- Core 8.7. Lexical names have a declaration site and a spelling.
   Program identity uses the former, reflection retains the latter.
   Source substitutions walk a context. The compiled descriptor indexes
   slots, without comparing generated strings to find a type. -/
namespace ThorElabTypes
open ThorFrontInfer (Ty Bindings substitute)
open ThorLocalTyping (Scope Symbol Meaning visible Nearest)
open ThorInvokePlan (offset)
set_option maxHeartbeats 2000000
variable {α : Type}

def slot (xs : List (String × α)) (name : String) :=
  offset name (xs.map Prod.fst) >>= fun i => (xs.map Prod.snd)[i]?

theorem nearest (xs : List (String × α)) (name : String) :
    slot xs name = xs.lookup name := by
  induction xs with
  | nil => rfl
  | cons head tail ih =>
    rcases head with ⟨x,v⟩
    by_cases h : name = x
    · subst x; simp [slot,offset,List.lookup]
    · simp only [slot,List.map_cons,offset,beq_eq_false_iff_ne.mpr h,
        Bool.false_eq_true,ite_false,List.lookup,beq_eq_false_iff_ne.mpr (Ne.symm h)] at *
      cases e : offset name (tail.map Prod.fst) <;> simp [e] at * <;> exact ih

def lexical (s : Scope) (name : String) := slot (visible s) name

theorem binds {s name v} : lexical s name = some v ↔ Nearest name (visible s) v := by
  rw [lexical,nearest,ThorLocalTyping.nearest]

theorem shadow (s : Scope) (x : String) (new : Symbol) :
    lexical (ThorLocalTyping.extend (ThorLocalTyping.enter s) [(x,new)]) x = some new := by
  rw [binds]
  exact .first

-- Resolve aliases at their declaration, before installing the new name.
-- A value with the same spelling hides an outer type.
def typeName (s : Scope) (name : String) : Option Ty := do
  let (_, .typeOf t) ← lexical s name | none
  return t

theorem alias {s x site t} (h : Nearest x (visible s) (site,.typeOf t)) :
    typeName s x = some t := by simp [typeName,binds.mpr h]

theorem hidden {s x site ts} (h : Nearest x (visible s) (site,.values ts)) :
    typeName s x = none := by simp [typeName,binds.mpr h]

-- Use the existing declaration typing rules for expression trees.
open ThorLocalTyping (Operators Expr Fact joined infer inferAll)
mutual
  def indexed (ops : Operators) (s : Scope) : Expr → Option Fact
    | .ref id => (lexical s id.1).map fun v => ⟨v.2,[⟨id,v⟩]⟩
    | .form h es => do
      let vs ← children ops s es
      return joined (← ops h (vs.map Fact.meaning)) vs
  def children (ops : Operators) (s : Scope) : List Expr → Option (List Fact)
    | [] => some []
    | x::xs => do return (← indexed ops s x)::(← children ops s xs)
end

mutual
  theorem tree (ops s e) : indexed ops s e = infer ops s e := by
    cases e with
    | ref id => simp [indexed,lexical,nearest,infer,ThorLocalTyping.resolve]
    | form h es => rw [indexed,infer,forest ops s es]
  theorem forest (ops s es) : children ops s es = inferAll ops s es := by
    cases es with
    | nil => rfl
    | cons e xs => simp only [children,inferAll,tree ops s e,forest ops s xs]
end

theorem reads {ops s e f} : indexed ops s e = some f ↔ ThorLocalTyping.Typed ops s e f := by
  rw [tree,ThorLocalTyping.inferExact]

-- Unary and binary type constructors carry tags, never pretty-printed
-- type text. A free name cannot be mistaken for an inferred type.
inductive Code where
  | fixed (v : Ty)
  | get (i : Option Nat)
  | unary (ctor : Ty → Ty) (x : Code)
  | pair (ctor : Ty → Ty → Ty) (x y : Code)

def emit (names : List String) : Ty → Code
  | .bind k | .use k => .get (offset k names)
  | .prior _ => .get none
  | .wrap k t => .unary (.wrap k) (emit names t)
  | .nominal k t => .unary (.nominal k) (emit names t)
  | .record k t => .unary (.record k) (emit names t)
  | .arg n t ts => .pair (.arg n) (emit names t) (emit names ts)
  | .mapOf k v => .pair Ty.mapOf (emit names k) (emit names v)
  | t => .fixed t

def run (slots : List Ty) : Code → Option Ty
  | .fixed v => some v
  | .get i => i >>= fun j => slots[j]?
  | .unary f x => f <$> run slots x
  | .pair f x y => do return f (← run slots x) (← run slots y)

def instantiate (bs : Bindings) (t : Ty) := run (bs.map Prod.snd) (emit (bs.map Prod.fst) t)

theorem substitution (bs t) : instantiate bs t = substitute bs t := by
  unfold instantiate
  induction t with
  | bind k | use k => exact nearest bs k
  | atom | endArgs | prior => rfl
  | _ => simp only [emit,run,substitute, *] <;> rfl

def canonical (bs t) := (instantiate bs t).bind ThorFrontWhere.normalize
theorem identityOf (bs t) : canonical bs t = ThorFrontWhere.identityOf bs t := by
  rw [canonical,substitution]; rfl

end ThorElabTypes
