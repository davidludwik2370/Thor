import ThorParsedJobs

/- Fold B2 forms into a host plan. An explicit wrapper owns the outer
   request, even in a constant initializer. Its subexpressions contribute
   only further explicit sites. Type-only operands do not execute. -/
namespace ThorParsedDemand
open ThorParsedJobs
open ThorParsedConstant (test eval)
open ThorParsedGraph (Entry)
open ThorParsedPlan (Recipe original)
open ThorParsedProgram (atSite fold)
open ThorSemanticSites
open ThorOccurrenceProject (Node)
open ThorStagePlan (Plan demand discover)
open ThorStageCache (Key)
open ThorFrontProject (Project)
open ThorFrontCatalog (Catalog)
open ThorFrontResolve (edge)
set_option maxRecDepth 10000
set_option maxHeartbeats 2600000

structure Scope where
  ordinal : Nat := 0
  constant : Bool := false
  barrier : Bool := false
  nested : Bool := false

abbrev Work := Plan Key
abbrev Step := Nat × (Scope → Option Work)

def groupPlan (xs : List Work) := xs.foldr Plan.seq Plan.skip
def many (xs : List Step) (s : Scope) := (xs.mapM (fun (a : Step) => a.2 s)).map groupPlan

theorem lexical (xs : List Work) : demand (groupPlan xs) = xs.flatMap demand := by
  induction xs <;> simp_all [groupPlan,demand]

def atId (xs : List Step) (i : Nat) (s : Scope) : Option Work := do
  let [(_,act)] := xs.filter (fun a => a.1 == i) | none
  act s

def truth (c : Catalog) (p : Project) (o : Settings) (f i : Nat) : Option Bool := do
  let t ← expression c p f i
  let v ← eval o.settings [] t
  test v

def visit (c : Catalog) (p : Project) (o : Settings) (f : Nat) (u : File) (i : Nat) (s : Scope) (explicit : Bool) : Option Work := do
  let k ← make c p o f u i s.ordinal explicit s.constant s.barrier
  return .visit ⟨k.facts,k⟩

def instances (es : List Entry) (n : Node) :=
  let found := es.zipIdx.filterMap fun (x : Entry × Nat) =>
    if x.1.2.2.origin.site == n.site then some (x.2+1) else none
  if found.isEmpty then [0] else found

theorem instanceAt {es : List Entry} {n : Node} {e : Entry} {i : Nat}
    (pos : es[i]? = some e) (home : e.2.2.origin.site = n.site) :
    i+1 ∈ instances es n := by
  have z : (e,i) ∈ es.zipIdx := by
    exact List.mem_zipIdx_iff_getElem?.mpr pos
  simp only [instances]
  have hit := (List.mem_filterMap (l := es.zipIdx) (f := fun (x : Entry × Nat) =>
    if x.1.2.2.origin.site == n.site then some (x.2+1) else none)
    (b := i+1)).mpr ⟨(e,i),z,by simp [home]⟩
  split
  · rename_i bad
    rw [List.isEmpty_iff.mp bad] at hit
    contradiction
  · exact hit

def quoted (u : File) (i : Nat) :=
  (edge u.l i "callee").any fun x =>
    ["type_of","size_of","align_of","typeid_of","offset_of"].any (builtin u x)

def arrange (c : Catalog) (p : Project) (o : Settings) (es : List Entry) (f : Nat)
    (u : File) (n : Node) (r : Recipe Step) (s : Scope) : Option Work := do
  let i := n.site.2
  let xs := original r
  match n.state with
  | .disabled _ => return .skip
  | .pending _ | .invalid _ => none
  | .enabled =>
    let guardVal := truth c p o f
    match r with
    | .gate b l right =>
      return ThorStagePlan.lazy (← l.2 s) b (guardVal l.1) (← right.2 s)
    | .choose g a b => return .branch (← g.2 s) (guardVal g.1) (← a.2 s) (← b.2 s)
    | _ =>
      match n.row.kind with
      | "Declaration" => many xs {s with constant := !u.arena.1.1.input.mutableRows.contains i}
      | "Procedure" =>
        let bodies ← (instances es n).mapM fun ord => many xs {ordinal := ord}
        return groupPlan bodies
      | "Run" =>
        let sub ← many xs {s with nested := true}
        return .seq sub (← visit c p o f u i s true)
      | "Runtime" => many xs {s with barrier := true}
      | "Call" =>
        if quoted u i then return .quote .skip
        let args ← many xs s
        if s.nested || (edge u.l i "callee").any (fun j => kind u j == "Directive") then return args
        return .seq args (← visit c p o f u i s false)
      | "If" =>
        let atRole := fun k => do atId xs (← edge u.l i k) s
        let optional := fun k => if (edge u.l i k).isSome then atRole k else some Plan.skip
        let g ← edge u.l i "cond"
        return .seq (← optional "init")
          (.branch (← atId xs g s) (guardVal g) (← atRole "body") (← optional "else"))
      | "WhenExpr" =>
        let g ← edge u.l i "cond"
        let cond ← atId xs g s
        return .seq cond (← many (xs.filter (·.1 != g)) s)
      | _ => many xs s

def plan (c p o es f u) := fold (fun i => ((i,fun _ => none) : Step))
  (fun n r => (n.site.2,arrange c p o es f u n r))

def unitPlan (c : Catalog) (p : Project) (o : Settings) (es : List Entry)
    (slot : ThorParsedIndex.Unit) : Option Work :=
  match slot.2.2 with
  | .inactive => some .skip
  | .parsed a =>
    let u := ThorParsedChecks.view c p slot.1 a
    (plan c p o es slot.1 u (atSite a 0)).2 {}
  | _ => none

def build (c p o es) :=
  ((ThorOccurrenceProject.project c).mapM (unitPlan c p o es)).map groupPlan

theorem ordered {c p o es w} (ok : build c p o es = some w) :
    ∃ xs, (ThorOccurrenceProject.project c).mapM (unitPlan c p o es) = some xs ∧
      discover w false [] = xs.flatMap demand := by
  obtain ⟨xs,h,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact ⟨xs,h,by rw [ThorStagePlan.once,lexical]⟩

theorem skipped (g : Work) (b r) :
    demand (ThorStagePlan.lazy g b (some b) r) = demand g := by
  rw [← ThorStagePlan.once,ThorStagePlan.skipped,ThorStagePlan.once]

theorem both (g l r : Work) :
    discover (.branch g none l r) false [] =
      demand g ++ (demand l ++ demand r).filter ThorStagePlan.required := by
  rw [ThorStagePlan.once]; rfl
end ThorParsedDemand
