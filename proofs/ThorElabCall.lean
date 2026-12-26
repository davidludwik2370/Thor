import ThorElabSpecialize

/- Bind an overload set at its lexical site and pass the selected instance
   to 8.6. Operand producers have already run in written order. Grouping
   below reads those saved values, never the original expressions. -/
namespace ThorElabCall
open ThorFrontInfer (Ty Bindings Actual)
open ThorFrontArguments (Bucket)
open ThorElabRank (Template Choice unique pick)
open ThorElabSpecialize
open ThorInvokePlan (Call Formal Default Meta Callee)
open ThorTyped (Key Site)
open ThorExpressions (Value Pack)
open ThorCompositionPilot (key)
open ThorLocalTyping (Scope)
set_option maxHeartbeats 2400000

abbrev Catalog := List (Key × List Template)

def lookup (native : Bool) (s : Scope) (db : Catalog) (name : String) : Option (List Template) := do
  let (site,.function _ _) ← if native then ThorElabTypes.lexical s name
                              else ThorLocalTyping.resolve s name | none
  db.lookup (key site)

theorem byScope (s db name) : lookup true s db name = lookup false s db name := by
  simp [lookup,ThorElabTypes.lexical,ThorElabTypes.nearest,ThorLocalTyping.resolve]

def select (native : Bool) (s : Scope) (db : Catalog) (name : String) (ex : Bindings) (args : List Actual) : Option Choice := do
  unique (pick native ex args (← lookup native s db name))

theorem selected (s db name ex args) :
    select true s db name ex args = select false s db name ex args := by
  simp only [select,byScope,ThorElabRank.selection]

theorem linked {s db name ex args c} (h : select true s db name ex args = some c) :
    ∃ ds, lookup false s db name = some ds ∧ c.decl ∈ ds ∧
      ThorElabRank.Applicable ex args c.decl c ∧ c.decl.enabled := by
  simp only [select,byScope,bind,Option.bind_eq_some_iff,ThorElabRank.uniqueOnly] at h
  obtain ⟨ds,ls,hs⟩ := h
  exact ⟨ds,ls,ThorElabRank.sound (by rw [hs]; simp)⟩

-- Literals keep their contextual conversion obligation. A stored
-- value uses canonical type identity, recursively through type arguments.
def tag (t : Ty) : Ty := match t with
  | .atom _ true => t
  | _ => (ThorFrontWhere.normalize t).getD t

def canonicalValue (v : Value) : Value := { v with ty := tag v.ty }

theorem unchanged (v : Value) : (canonicalValue v).cells = v.cells := rfl

abbrev Defaults := List (ThorFrontFiles.Location × Default)
def formal (defs : Defaults) (b : Bucket) (t : Ty) : Option Formal := do
  let fallback ← match b.field.mode,b.given with
    | .fallback loc,[] => defs.lookup loc
    | _,_ => some Default.required
  return ⟨b.field.name,t,match fallback with
    | .constant v => .constant (canonicalValue v)
    | d => d⟩

theorem override (defs f a xs t) :
    formal defs ⟨f,a::xs⟩ t = some ⟨f.name,t,.required⟩ := by
  cases f.mode <;> simp [formal] <;> rfl

def actuals (b : Bucket) (t : Ty) : List ThorInvokePlan.Actual :=
  if b.field.mode == .variadic then [⟨t,some b.field.name⟩]
  else b.given.map fun a => ⟨tag a.ty,some b.field.name⟩

-- The static interface supplies labels and defaults even if a runtime
-- callback was reassigned to an implementation with different spellings.
def signature (e : Effects) (c : Choice) :=
  Ty.arg (if e.pureFn then "fn" else "proc") (ThorLocalTyping.pack c.inputs)
    (ThorLocalTyping.pack c.outputs)

def accepts (e : Effects) (c : Choice) : Callee → Bool
  | .direct _ => true
  | .indirect ty => tag ty == signature e c

def call (site : Site) (dest : Callee) (e : Effects) (defs : Defaults) (m : Meta)
    (c : Choice) : Option Call := do
  guard (c.inputs.length == c.groups.length)
  guard (accepts e c dest)
  let fields := c.groups.zip c.inputs
  let fs ← fields.mapM fun (b,t) => formal defs b t
  let result : Call := ⟨site,dest,profile e c,fs,
    fields.flatMap (fun (b,t) => actuals b t),m⟩
  guard (ThorInvokePlan.names result).isSome
  return result

theorem incompatible {e c ty} (bad : tag ty ≠ signature e c) (site defs m) :
    call site (.indirect ty) e defs m c = none := by
  simp [call,accepts,bad,guard,Alternative.failure]

def direct (r : Registry) (e : Effects) (known : List (Nat × Key)) (site : Site) (defs : Defaults) (m : Meta) (c : Choice) : Option Call := do
  let k ← address r (specialize e known c)
  call site (.direct k) e defs m c

theorem destination {r e known p defs m c z} (h : direct r e known p defs m c = some z) :
    ∃ k, z.dest = .direct k ∧ entry r k = some (specialize e known c) ∧
      z.profile = profile e c := by
  simp only [direct,call,bind,Option.bind_eq_some_iff] at h
  obtain ⟨k,addr,_,_,_,_,_,_,_,_,eq⟩ := h
  cases eq; exact ⟨k,rfl,resolves addr,rfl⟩

-- The ABI of an indirect target must agree, including effect information.
def accept (r : Registry) (k : Key) (e : Effects) (c : Choice) :=
  (entry r k).any fun s => s.abi == profile e c

theorem compatible {r k s} (addr : address r s = some k) (e c) :
    accept r k e c = true ↔ s.abi = profile e c := by
  simp [accept,resolves addr]

abbrev Saved := List (ThorFrontFiles.Location × Value)
abbrev Bundle := Ty → Pack → Option Value

def grab (native : Bool) (xs : Saved) (a : Actual) : Option Value := do
  let v ← if native then (xs.map Prod.snd)[(xs.map Prod.fst).idxOf a.site]?
            else xs.lookup a.site
  guard (tag v.ty == tag a.ty)
  return canonicalValue v

theorem column (xs : Saved) (x : ThorFrontFiles.Location) :
    (xs.map Prod.snd)[(xs.map Prod.fst).idxOf x]? = xs.lookup x := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : a.1 = x
    · subst x; simp [List.lookup]
    · simp [List.idxOf_cons,List.lookup,h,beq_eq_false_iff_ne.mpr (Ne.symm h),ih]

theorem saved (xs a) : grab true xs a = grab false xs a := by simp only [grab,column,↓reduceIte,Bool.false_eq_true]

def operands (native : Bool) (make : Bundle) (xs : Saved) (b : Bucket) (t : Ty) :
    Option Pack := do
  let vs ← b.given.mapM (grab native xs)
  if b.field.mode != .variadic then return vs
  if b.given.any (fun a => a.spread || a.label.isSome) then
    guard (vs.length == 1)
    return vs
  return [← make t vs]

def arguments (native : Bool) (make : Bundle) (xs : Saved) (c : Choice) : Option Pack := do
  guard (xs.map Prod.fst).Nodup
  guard ((c.groups.flatMap Bucket.given).map Actual.site).Nodup
  guard (c.inputs.length == c.groups.length)
  return (← (c.groups.zip c.inputs).mapM fun (b,t) => operands native make xs b t).flatten

theorem regroup (make xs c) :
    arguments true make xs c = arguments false make xs c := by
  simp only [arguments,operands,funext (saved xs)]

theorem moved (w z make xs c) :
    (arguments true make xs c >>= ThorInvokePlan.marshal w (ThorInvokePlan.plan z)) =
    (arguments false make xs c >>= ThorInvokePlan.bind w z) := by
  rw [regroup,funext (ThorInvokePlan.parameters w z)]

end ThorElabCall
