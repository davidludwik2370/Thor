import ThorRegionLocal

/- Core 8.6. Explicit operands have already been evaluated by the pack
   algebra, in written order. The source binds names. The target reads
   numbered saved values. Neither may evaluate a producer while binding. -/
namespace ThorInvokePlan
open ThorExpressions
open ThorFrontInfer (Ty)
open ThorTyped (Key Site WordSize)
open ThorExpressionSlots (convert)
open ThorCompositionPilot (World)

inductive Capture where
  | argument (index : Nat)
  | whole
  | location
  deriving DecidableEq, Repr

-- A resolved signature includes effects, calling convention and contract
-- identity. Formal spellings belong to the call interface, not the ABI.
structure Profile where
  args : Shape
  results : Shape
  pureFn : Bool := false
  convention : Nat := 0
  contract : Nat := 0
  captures : List Capture := []
  deriving DecidableEq, Repr

-- A specialized callback default is a procedure value in the declaration
-- environment. A resolved constant has no runtime initializer. Metadata
-- references refer exclusively to the original calling source.
inductive Default where
  | required
  | constant (v : Value)
  | callerDefault (id : Capture)
  | automatic (id : Capture)
  deriving DecidableEq, Repr

structure Formal where
  name : String
  ty : Ty
  fallback : Default := .required
  deriving DecidableEq, Repr

structure Actual where
  ty : Ty
  name : Option String := none
  deriving DecidableEq, Repr

abbrev Meta := List (Capture × Value)

inductive Callee where
  | direct (k : Key)
  | indirect (ty : Ty)
  deriving DecidableEq, Repr

structure Call where
  site : Site
  dest : Callee
  profile : Profile
  formals : List Formal
  supplied : List Actual
  original : Meta := []
  deriving DecidableEq, Repr

def sig (c : Call) : Sig :=
  let xs := c.supplied.map Actual.ty
  ⟨match c.dest with | .direct _ => xs | .indirect t => t::xs,c.profile.results⟩

-- Logical code identities include package and specialization. Encode
-- the package one above its index to reserve the all-zero triple for
-- nil while keeping the slot width fixed across reassignments.
def vacant (t : Ty) : Value := ⟨t,[0,0,0]⟩
def handle (t : Ty) (k : Key) : Value :=
  ⟨t,[↑k.packageId+1,k.declaration,k.specialization]⟩

def decode (t : Ty) (v : Value) : Option Key := do
  guard (v.ty == t)
  let [p,d,i] := v.cells | none
  guard (0 < p ∧ 0 ≤ d ∧ 0 ≤ i)
  return ⟨p.toNat-1,d.toNat,i.toNat⟩

theorem identity (t k) : decode t (handle t k) = some k := by
  cases k; simp [decode,handle,guard]

theorem distinct {t k l} (eq : handle t k = handle t l) : k = l := by
  have a := identity t k
  rw [eq,identity] at a
  exact Option.some.inj a.symm

theorem nilHandle (t) : decode t (vacant t) = none := by simp [decode,vacant,guard]

theorem width (t k) : (handle t k).cells.length = (vacant t).cells.length := rfl

def select : Callee → Pack → Option (Key × Pack)
  | .direct k,xs => some (k,xs)
  | .indirect _,[] => none
  | .indirect t,f::xs => (decode t f).map fun k => (k,xs)

theorem dynamicTarget (t k xs) :
    select (.indirect t) (handle t k::xs) = some (k,xs) := by simp [select,identity]

-- Type-only parameters have already been discharged by specialization.
-- A flattened actual occupies one runtime slot, including every value
-- forwarded from a multi-result operand.
def labels (fs : List Formal) : List Actual → Nat → Option (List String)
  | [],_ => some []
  | a::xs,i => do
    let name ← match a.name with
      | some name => some name
      | none => (fs[i]?).map Formal.name
    return name :: (← labels fs xs (i+1))

def explicit : Default → Bool
  | .automatic _ => false
  | _ => true

-- Capture the parameter position, not the spelling in the callee.
def captures (fs : List Formal) := fs.filterMap fun f =>
  match f.fallback with
  | .automatic what => some what
  | _ => none

def metadataOK (c : Call) :=
  let n := c.formals.length - c.profile.captures.length
  captures c.formals == c.profile.captures &&
    (c.formals.take n).all (fun f => explicit f.fallback) &&
    c.profile.captures.all (fun
      | .argument i => decide (i < n)
      | _ => true)

-- A positional argument cannot follow a named one, even when the
-- two would occupy distinct slots. Enforce this at the public plan
-- boundary as well as in candidate grouping.
def ordered (args : List Actual) :=
  (args.dropWhile (·.name.isNone)).all (·.name.isSome)

def names (c : Call) : Option (List String) := do
  let ns ← labels c.formals c.supplied 0
  guard (metadataOK c)
  guard (ordered c.supplied)
  guard (c.formals.map Formal.ty == c.profile.args)
  guard (c.formals.map Formal.name).Nodup
  guard ns.Nodup
  guard (ns.all fun n => c.formals.any fun f => f.name == n && explicit f.fallback)
  return ns

def omitted (metadata : Meta) : Default → Option Value
  | .required => none
  | .constant v => some v
  | .automatic i | .callerDefault i => metadata.lookup i

def bindOne (w : WordSize) (m : Meta) (args : List (String × Value)) (f : Formal) :=
  (args.lookup f.name <|> omitted m f.fallback) >>= convert false w f.ty

def bind (w : WordSize) (c : Call) (xs : Pack) : Option Pack := do
  let ns ← names c
  guard (xs.length == ns.length)
  c.formals.mapM (bindOne w c.original (ns.zip xs))

inductive Load where
  | argument (index : Nat)
  | literal (v : Value)
  | missing
  deriving DecidableEq, Repr

def offset (n : String) : List String → Option Nat
  | [] => none
  | x::xs => if x == n then some 0 else (offset n xs).map Nat.succ

def load (ns : List String) (m : Meta) (f : Formal) : Load :=
  match offset f.name ns with
  | some i => .argument i
  | none => match omitted m f.fallback with
    | some v => .literal v
    | none => .missing

def get (xs : Pack) : Load → Option Value
  | .argument i => xs[i]?
  | .literal v => some v
  | .missing => none

theorem forwarded {ns m f i} (h : offset f.name ns = some i) :
    load ns m f = .argument i := by simp [load,h]

theorem lookup (n : String) (ns : List String) (xs : Pack) (len : xs.length = ns.length) :
    (ns.zip xs).lookup n = (offset n ns >>= fun i => xs[i]?) := by
  induction ns generalizing xs with
  | nil => simp [offset]
  | cons a ns ih =>
    cases xs with
    | nil => simp at len
    | cons x xs =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      by_cases h : a = n
      · simp [offset,h]
      · simp [offset,List.lookup,h,beq_eq_false_iff_ne.mpr (Ne.symm h),ih xs len]
        cases offset n ns <;> rfl

theorem present {n ns i} (h : offset n ns = some i) : i < ns.length := by
  induction ns generalizing i with
  | nil => contradiction
  | cons x xs ih =>
    simp only [offset] at h
    split at h
    · cases h; simp
    · obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp h
      exact Nat.succ_lt_succ (ih hj)

abbrev Copy := Ty × Load

def read (w : WordSize) (xs : Pack) (a : Copy) :=
  get xs a.2 >>= convert true w a.1

def copy (m : Meta) (ns : List String) (f : Formal) : Copy := (f.ty,load ns m f)

theorem fetch (w m ns xs f) (len : List.length xs = List.length ns) :
    read w xs (copy m ns f) = bindOne w m (ns.zip xs) f := by
  have same : convert true w f.ty = convert false w f.ty :=
    funext fun x => ThorExpressionSlots.agreement w f.ty x
  simp only [read,copy,load,bindOne,lookup _ _ _ len,same]
  cases e : offset f.name ns with
  | none => cases omitted m f.fallback <;> rfl
  | some i =>
    have hi := present e
    have ok : i < xs.length := by omega
    simp [get,List.getElem?_eq_getElem ok]

structure Plan where
  arity : Nat
  ops : List Copy
  deriving DecidableEq, Repr

def plan (c : Call) : Option Plan := do
  let ns ← names c
  return ⟨ns.length,c.formals.map (copy c.original ns)⟩

def marshal (w : WordSize) (p : Option Plan) (xs : Pack) : Option Pack := do
  let q ← p
  guard (xs.length == q.arity)
  q.ops.mapM (read w xs)

theorem incompatible {c : Call} (h : metadataOK c = false) : plan c = none := by
  unfold plan names
  cases labels c.formals c.supplied 0 <;> simp only [h] <;> rfl

theorem parameters (w c xs) : marshal w (plan c) xs = bind w c xs := by
  unfold marshal plan bind
  cases names c with
  | none => rfl
  | some ns =>
    by_cases h : xs.length = ns.length
    · simp [h,List.mapM_map,Function.comp_def,fetch _ _ _ _ _ h]
    · simp [h,guard]; rfl

end ThorInvokePlan
