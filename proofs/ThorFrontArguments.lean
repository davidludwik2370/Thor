import ThorFrontInfer

/- Keep omitted defaults out of candidate scoring, while reporting their
   declaration sites. Track supplied arguments separately so that a default
   cannot compensate for a dropped call-site occurrence. -/
namespace ThorFrontArguments
open ThorFrontFiles ThorFrontInfer

inductive Mode where
  | required
  | fallback (atDecl : Location)
  | variadic
  deriving Repr, DecidableEq

structure Field where
  name : String
  ty : Ty
  mode : Mode
  deriving Repr, DecidableEq

structure Bucket where
  field : Field
  given : List Actual
  deriving Repr, DecidableEq

def sites (b : Bucket) : List Location :=
  match b.given, b.field.mode with
  | [],.fallback pos => [pos]
  | xs,_ => xs.map Actual.site

def valid (b : Bucket) : Bool :=
  match b.field.mode with
  | .required => b.given.length == 1
  | .fallback _ => b.given.length ≤ 1
  | .variadic => true

def takeArgs (f : Field) (args : List Actual) : Option (List Actual × List Actual) := do
  let plain := args.takeWhile (·.label.isNone)
  if !plain.isEmpty then
    let n := if f.mode == .variadic then plain.length else 1
    return (args.take n,args.drop n)
  guard (args.all fun a => a.label.isSome)
  let hit := args.filter fun a => a.label == some f.name
  guard (hit.length ≤ 1)
  return (hit,args.filter fun a => a.label != some f.name)

def group : List Field → List Actual → Option (List Bucket)
  | [],[] => some []
  | [],_::_ => none
  | f::fs,args => do
    let (xs,rest) ← takeArgs f args
    let b := Bucket.mk f xs
    guard (valid b)
    return b :: (← group fs rest)

theorem partitioned {f args xs ys} (ok : takeArgs f args = some (xs,ys)) :
    (xs ++ ys).Perm args := by
  cases full : (args.takeWhile (·.label.isNone)).isEmpty with
  | false => simp [takeArgs,full] at ok; obtain ⟨rfl,rfl⟩ := ok; rw [List.take_append_drop]
  | true =>
    simp [takeArgs,full,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,rfl,rfl⟩ := ok
    exact List.filter_append_perm (fun a : Actual => a.label == some f.name) _

theorem grouped {fs args bs} (ok : group fs args = some bs) :
    bs.map Bucket.field = fs ∧ (bs.flatMap Bucket.given).Perm args ∧
    ∀ b ∈ bs, valid b = true := by
  induction fs generalizing args bs with
  | nil =>
    cases args <;> simp [group] at ok
    subst bs; simp
  | cons f fs ih =>
    simp only [group,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨xs,ys⟩,taken,_,pass,rest,next,eq⟩ := ok
    cases eq
    obtain ⟨fields,perm,all⟩ := ih next
    have good : valid ⟨f,xs⟩ = true := by
      by_cases h : valid ⟨f,xs⟩ = true
      · exact h
      · simp [guard,h,Alternative.failure] at pass
    refine ⟨by simp [fields],?_,by simp [good]; exact all⟩
    exact (List.Perm.append_left xs perm).trans (partitioned taken)

-- A named variadic value and a spread both denote a whole slice.
-- Passing a slice without either marker denotes one slice element.
def pattern (f : Field) (a : Actual) :=
  if f.mode == .variadic && (a.spread || a.label.isSome) then
    Ty.wrap "[]" f.ty
  else f.ty

def pairs (bs : List Bucket) :=
  bs.flatMap fun b => b.given.map fun a => (pattern b.field a,a.ty)

theorem packed (key ty a) :
    pattern ⟨key,ty,.variadic⟩ a =
      if a.spread || a.label.isSome then Ty.wrap "[]" ty else ty := by
  simp [pattern]

theorem unusedDefault (name ty pos) :
    sites ⟨⟨name,ty,.fallback pos⟩,[]⟩ = [pos] ∧
    pairs [⟨⟨name,ty,.fallback pos⟩,[]⟩] = [] := by exact ⟨rfl,rfl⟩

theorem supplied (f x xs) : sites ⟨f,x::xs⟩ = (x::xs).map Actual.site := by rfl

theorem variadic (key ty) (xs : List Actual) (h : ∀ x ∈ xs, x.label.isNone = true) :
    group [⟨key,ty,.variadic⟩] xs = some [⟨⟨key,ty,.variadic⟩,xs⟩] := by
  have eq : xs.takeWhile (·.label.isNone) = xs := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp [List.takeWhile,h a (by simp),ih fun v hv => h v (by simp [hv])]
  cases xs with
  | nil => rfl
  | cons x xs =>
    simp [group,takeArgs,eq,valid,guard]
end ThorFrontArguments
