import ThorFrontFrames

/- Projection of the packet after feature annotations. The input has the
   unmodified kinds and roles from the Odin walk. Pure/implicit flags and
   layout annotations are orthogonal to this kind and role projection. -/
namespace ThorFrontOverlay
open ThorFrontFrames ThorIndexFrontend ThorIndexRoute ThorFrontRoles ThorFrontLookup

structure Feature where
  tag : String
  span : Span
  selector : Option Span
  deriving DecidableEq, Repr

def accepts (f : Feature) (r : Row) :=
  r.span == f.span && ThorFrontSyntax.target f.tag == some r.kind

def overrideRole (e : Edges Span) (name : String) (s : Option Span) : Edges Span :=
  match s with
  | none => e
  | some val => { e with roles := (name,val) :: e.roles.filter (·.1 != name) }

def patch (f : Feature) (r : Row) : Row :=
  if ["PureFunction","PureFunctionType","ImplicitReturn"].contains f.tag then r
  else
    let edges :=
      if ["Run","Runtime"].contains f.tag then
        overrideRole r.wire "expr" ((r.wire.groups.lookup "args").bind List.head?)
      else if ["SwitchExpr","CompileSwitchExpr","CompileSwitch"].contains f.tag then
        overrideRole r.wire "selector" f.selector
      else r.wire
    { r with kind := f.tag, wire := edges }

def oneFeature (f : Feature) : Wire → Wire
  | [] => []
  | r::rs => if accepts f r then patch f r :: rs else r :: oneFeature f rs

def applyAll (w : Wire) (fs : List Feature) := fs.foldl (fun a f => oneFeature f a) w

theorem exactTarget {r f} : accepts f r = true ↔
    r.span = f.span ∧ ThorFrontSyntax.target f.tag = some r.kind := by simp [accepts]

theorem priority {f} {before : Wire} {r} {after : Wire}
    (skip : ∀ x ∈ before, accepts f x = false) (hit : accepts f r = true) :
    oneFeature f (before ++ r :: after) = before ++ patch f r :: after := by
  induction before with
  | nil => simp [oneFeature,hit]
  | cons x xs ih =>
    simp only [List.cons_append,oneFeature,skip x (by simp)]
    simp [ih (fun y hy => skip y (by simp [hy]))]

theorem untouched {f} {w : Wire} (no : ∀ r ∈ w, accepts f r = false) : oneFeature f w = w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    simp [oneFeature,no x (by simp),ih (fun y hy => no y (by simp [hy]))]

theorem runOperand {f : Feature} {r : Row} {s spans} (tag : f.tag = "Run" ∨ f.tag = "Runtime")
    (args : r.wire.groups.lookup "args" = some (s :: spans)) :
    (patch f r).wire.roles.lookup "expr" = some s := by
  rcases tag with tag|tag <;> simp [patch,tag,overrideRole,args]

theorem switchSelector {f : Feature} {r : Row} {s}
    (tag : f.tag = "SwitchExpr" ∨ f.tag = "CompileSwitchExpr" ∨ f.tag = "CompileSwitch")
    (sel : f.selector = some s) :
    (patch f r).wire.roles.lookup "selector" = some s := by
  rcases tag with tag|tag|tag <;> simp [patch,tag,overrideRole,sel]

def skeleton (r : Row) := (r.parent,r.span,r.name,r.op,r.wire.groups)
theorem shape (r : Row) (f : Feature) : skeleton (patch f r) = skeleton r := by
  unfold patch
  split
  · rfl
  · simp only [skeleton]
    split <;> try split
    all_goals simp only [overrideRole] <;> split <;> rfl

theorem preserved (w : Wire) (f : Feature) :
    (oneFeature f w).map skeleton = w.map skeleton := by
  induction w with
  | nil => rfl
  | cons r rs ih => rw [oneFeature]; split <;> simp [ih,shape]

theorem stable (w : Wire) (fs : List Feature) :
    (applyAll w fs).map skeleton = w.map skeleton := by
  induction fs generalizing w with
  | nil => rfl
  | cons f fs ih => exact (ih (oneFeature f w)).trans (preserved w f)

theorem order {w : Wire} (h : Ordered w) (fs : List Feature) : Ordered (applyAll w fs) := by
  intro i p hp
  have eq := congrArg (fun l => l[i]?) (stable w fs)
  simp only [List.getElem?_map] at eq
  have same := congrArg (fun x => x.bind Prod.fst) eq
  simp only [Option.bind_map] at same
  exact h i p (same.symm.trans hp)

theorem lookup {w : Wire} (h : Ordered w) (fs : List Feature)
    {i : Nat} (site : i < w.length) (buckets : Nat → Frame) (name : String) (c : Candidate) :
    let a := applyAll w fs
    query a i buckets name = some c ↔ Admits name c ∧ ∃ before after,
      ((lexical a a.length i).map buckets).flatten = before ++ c :: after ∧
      ∀ d ∈ before, ¬Admits name d := by
  have same := congrArg List.length (stable w fs)
  simp only [List.length_map] at same
  exact nearest (order h fs) (by rw [same]; exact site) buckets name c

end ThorFrontOverlay
