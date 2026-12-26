import ThorParsedOperand
namespace ThorParsedWrite
open ThorParsedOperand
open ThorInvokeFrame (Layout)
open ThorExpressions (Pack)
open ThorLocalTyping (Slot accepts)
open ThorSemanticSites
open ThorParsedChecks (location)
open ThorFrontResolve (edge ids)
open ThorTyped (Site)
open ThorFrontInfer (Ty)
open ThorRegionCode (Stmt Atom)
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000

abbrev Region := Layout → Stmt Term
abbrev Places := Layout → List (ThorAssignments.Destination Term)
abbrev Step := Vars × Pack × Region
abbrev Targets := List (Site × Slot × Nat × Option Read)
def size (slots : Pack) := (slots.flatMap (·.cells)).length

def offset (vars : Vars) := vars.foldl (fun n x => max n (x.2.2.1 + x.2.2.2)) 0
def install (ctx : Context) : Nat → List Slot → Option (Vars × Pack × Targets)
  | _,[] => some ([],[],[])
  | base,((name,pos),t)::xs => do
    let n ← extent ctx t
    let blank := name == "_"
    let slot : Cell := (pos,t,base,n)
    let (tail,vs,ds) ← install ctx (if blank then base else base+n) xs
    let site : Site := ⟨ctx.file,pos,pos+(ThorFrontResolve.spelling name).length⟩
    let d := (site,((name,pos),t),n,if blank then none else some (address site slot))
    if blank then return (tail,vs,d::ds)
    return (slot::tail,⟨t,List.replicate n 0⟩::vs,d::ds)

theorem installed {ctx base slots vars vs ds}
    (ok : install ctx base slots = some (vars,vs,ds)) :
    ds.map (fun d => d.2.1) = slots ∧
    vars.map (·.1) = (slots.filter (·.1.1 != "_")).map (·.1.2) ∧
    vars.map (·.2.1) = vs.map (·.ty) ∧
    ∀ x ∈ vars, base ≤ x.2.2.1 ∧ x.2.2.1 + x.2.2.2 ≤ base + size vs := by
  induction slots generalizing base vars vs ds with
  | nil => simp [install] at ok; obtain ⟨rfl,rfl,rfl⟩ := ok; simp
  | cons slot xs ih =>
    rcases slot with ⟨⟨name,pos⟩,ty⟩
    rw [install] at ok
    obtain ⟨n,_,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨v,ys,d⟩,next,h⟩ := Option.bind_eq_some_iff.mp rest
    by_cases blank : name = "_"
    · simp [blank] at next h
      obtain ⟨rfl,rfl,rfl⟩ := h
      obtain ⟨a,b,c,r⟩ := ih next
      exact ⟨by simp [a,blank],by simp [blank,b],c,r⟩
    · simp [blank] at next h
      obtain ⟨rfl,rfl,rfl⟩ := h
      obtain ⟨a,b,c,r⟩ := ih next
      refine ⟨by simp [a],by simp [blank,b],by simp [c],?_⟩
      intro x mem
      simp only [size,List.flatMap_cons,List.length_append,List.length_replicate]
      rcases List.mem_cons.mp mem with rfl|later
      · exact ⟨Nat.le_refl _,by dsimp; omega⟩
      · have bound := r x later
        unfold size at bound
        omega

def writes (ds : Targets) : Places := fun l => ds.map fun (p,x,n,a) =>
  ⟨p,x,n,a.map (· l)⟩

def commit (p : Site) (ds : Targets) (xs : List Operand) : Region :=
  fun l => .exec (.assign ⟨p,writes ds l,gathered xs l⟩)

def inputs (ctx : Context) (vars : Vars) (i : Nat) (k : String) := do
  let xs ← group ctx.unit i k
  xs.mapM (operand ctx vars)

def binder (ctx : Context) (i : Nat) := (ids ctx.unit.l i).map fun x =>
  (name ctx.unit x,(site ctx.unit x).first)
def hint (ctx : Context) (i : Nat) : Option (Option Ty) :=
  match edge ctx.unit.l i "type" with
  | none => some none
  | some k => (ThorParsedTerms.scalarType ctx.unit k).map some

def declaration (ctx : Context) (vars : Vars) (i base : Nat) : Option Step := do
  guard (!scopedOwner ctx.unit i)
  let xs ← inputs ctx vars i "values"
  let slots ← ThorLocalTyping.layout accepts (← hint ctx i) (binder ctx i) (types xs)
  let (vs,init,ds) ← install ctx base slots
  return (vs ++ vars,init,commit (location ctx.file ctx.unit i) ds xs)

theorem localScope {ctx vars i base after init run}
    (ok : declaration ctx vars i base = some (after,init,run)) :
    ∃ xs annotation slots vs ds,
      inputs ctx vars i "values" = some xs ∧ hint ctx i = some annotation ∧
      ThorLocalTyping.Layout accepts annotation (binder ctx i) (types xs) slots ∧
      install ctx base slots = some (vs,init,ds) ∧ after = vs ++ vars ∧
      ds.map (·.2.1) = slots ∧ run = commit (location ctx.file ctx.unit i) ds xs := by
  simp only [declaration,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,_,xs,a,t,b,slots,c,⟨vs,ys,ds⟩,d,h,rfl,rfl⟩ := ok
  exact ⟨xs,t,slots,vs,ds,a,b,ThorLocalTyping.layoutExact.mp c,d,h.symm,(installed d).1,rfl⟩

def destination (ctx : Context) (vars : Vars) (i : Nat) (t : Ty) : Option (Site × Slot × Nat × Option Read) := do
  let u := ctx.unit
  let p := location ctx.file u i
  if kind u i == "Ident" && name u i == "_" then return (p,(("_",p.first),t),← extent ctx t,none)
  let ([ty],_,some addr) ← operand ctx vars i | none
  guard (accepts ty t)
  return (p,((name u i,p.first),ty),← extent ctx ty,some addr)

def assignment (ctx : Context) (vars : Vars) (i : Nat) : Option Region := do
  let xs ← inputs ctx vars i "rhs"
  let lhs ← group ctx.unit i "lhs"
  guard (lhs.length == (types xs).length)
  let ds ← (lhs.zip (types xs)).mapM fun (x,t) => destination ctx vars x t
  let p := location ctx.file ctx.unit i
  let k := op ctx.unit i
  if k == "=" then return commit p ds xs
  let [d] := ds | none
  guard (k.endsWith "=" && d.2.2.2.isSome)
  let binary ← arith (k.dropEnd 1).toString
  let [t] := types xs | none
  return fun l => .exec (.update (.binary d.2.1.2 t binary)
    ⟨d.1,d.2.1,d.2.2.1,d.2.2.2.map (· l)⟩ (gathered xs l))
end ThorParsedWrite
