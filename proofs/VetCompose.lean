import VetScope

/- Proofs are organized as a finite dependency graph in reverse topological
   order. Every direct call and every admitted callback target must have its
   own checked specialization in the strict suffix. No recursive assumptions. -/
namespace VetFn
open VetAccess VetStorage

def Actions.links : Actions → List Link
  | .done => []
  | .call l b => l :: b.links
  | .block a b => a.links ++ b.links
  | .use _ _ b | .alloc b | .free _ b | .later _ b => b.links

def Routes.links : Routes → List Link
  | .path a _ => a.links
  | .branch a b => a.links ++ b.links

def Routes.matchesResult (owned : Bool) : Routes → Bool
  | .path _ .scalar => !owned
  | .path _ (.give _) => owned
  | .branch a b => a.matchesResult owned && b.matchesResult owned

structure Entry where
  key : Key
  body : Routes

def forwardsAll (owner : Key) : List (Option Nat) → List (List Target) → Bool
  | [], [] => true
  | none :: rest, ts :: more => ts.length == 1 && forwardsAll owner rest more
  | some i :: rest, ts :: more =>
      decide (owner.callbacks[i]? = some ts) && forwardsAll owner rest more
  | _, _ => false

theorem forwarded_coverage (owner : Key) (args : List (Option Nat)) (sets : List (List Target))
    (ok : forwardsAll owner args sets = true) (j i : Nat)
    (fromArg : args[j]? = some (some i)) :
    owner.callbacks[i]? = sets[j]? := by
  induction args generalizing sets j with
  | nil => simp at fromArg
  | cons a rest ih =>
    cases sets with
    | nil => cases a <;> simp [forwardsAll] at ok
    | cons ts more =>
      cases j with
      | zero =>
        simp at fromArg
        subst a
        simp [forwardsAll] at ok
        exact ok.1
      | succ n =>
        apply ih more _ n (by simpa using fromArg)
        cases a <;> simp [forwardsAll] at ok <;> exact ok.2

def checkedTargets (owner : Key) (l : Link) : Bool :=
  match l.via with
  | none => l.targets.length == 1 && l.targets.all (fun t => forwardsAll owner l.forwards t.callbacks)
  | some i => decide (owner.callbacks[i]? = some (l.targets.map Key.target)) &&
      (l.forwards.isEmpty && l.targets.all (fun t => t.callbacks.isEmpty))

theorem callback_coverage (owner : Key) (l : Link) (i : Nat) (via : l.via = some i)
    (ok : checkedTargets owner l = true) (targets : List Target)
    (bound : owner.callbacks[i]? = some targets) (t : Target) (choice : t ∈ targets) :
    ∃ k ∈ l.targets, k.target = t := by
  simp [checkedTargets,via,bound] at ok
  rw [ok.1] at choice
  exact List.mem_map.mp choice

def linked (deps : List Entry) (l : Link) : Bool :=
  !l.targets.isEmpty && l.args.length == (l.signature.params.filter Prod.fst).length &&
    l.targets.all fun k => decide (k.signature = l.signature) &&
      decide (k ∈ deps.map Entry.key)

def checkGraph : List Entry → Bool
  | [] => true
  | e :: deps =>
    decide (e.key ∉ deps.map Entry.key) &&
    e.body.matchesResult e.key.signature.owns &&
    e.body.links.all (fun l => checkedTargets e.key l && linked deps l) &&
    check [] 0 (normalize e.body) && checkGraph deps

def graphCost : List Entry → Nat
  | [] => 0
  | e :: deps => cost (normalize e.body) +
      (e.body.links.map (fun l => l.targets.length)).sum + graphCost deps

def admitGraph (budget : Nat) (g : List Entry) :=
  !g.isEmpty && decide (graphCost g ≤ budget) && checkGraph g

def Compatible (deps : List Entry) (l : Link) :=
  l.targets ≠ [] ∧ l.args.length = (l.signature.params.filter Prod.fst).length ∧
  ∀ k ∈ l.targets, k.signature = l.signature ∧ ∃ d ∈ deps, d.key = k

theorem linked_exact (deps : List Entry) (l : Link) :
    linked deps l = true ↔ Compatible deps l := by
  simp [linked, Compatible, List.mem_map, and_assoc]

def SafeEntry (e : Entry) :=
  e.body.matchesResult e.key.signature.owns = true ∧ ∀ c : Caller, e.body.Pre c

def Verified : List Entry → Prop
  | [] => True
  | e :: deps => e.key ∉ deps.map Entry.key ∧ SafeEntry e ∧
    (∀ l ∈ e.body.links, checkedTargets e.key l = true ∧ Compatible deps l) ∧ Verified deps

theorem graph_exact (g : List Entry) : checkGraph g = true ↔ Verified g := by
  induction g with
  | nil => simp [checkGraph, Verified]
  | cons e deps ih =>
    have entry : check [] 0 (normalize e.body) = true ↔ ∀ c : Caller, e.body.Pre c := by
      simpa [admitBody] using scoped_floor (cost (normalize e.body)) e.body
    simp only [checkGraph, Verified, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      linked_exact, entry, ih, SafeEntry]
    constructor
    · rintro ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩; exact ⟨a,⟨b,d⟩,c,e⟩
    · rintro ⟨a,⟨b,d⟩,c,e⟩; exact ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩

theorem graph_floor (budget : Nat) (g : List Entry) :
    admitGraph budget g = true ↔ g ≠ [] ∧ graphCost g ≤ budget ∧ Verified g := by
  simp [admitGraph, graph_exact, and_assoc]

theorem member_safe {g : List Entry} (cert : Verified g) {e : Entry} (mem : e ∈ g) :
    SafeEntry e ∧ ∀ l ∈ e.body.links, checkedTargets e.key l = true ∧ Compatible g l := by
  induction g with
  | nil => simp at mem
  | cons head deps ih =>
    have step : SafeEntry e ∧ ∀ l ∈ e.body.links, checkedTargets e.key l = true ∧ Compatible deps l := by
      rcases List.mem_cons.mp mem with same | prior
      · subst head; exact ⟨cert.2.1,cert.2.2.1⟩
      · exact ih cert.2.2.2 prior
    refine ⟨step.1, fun l site => ?_⟩
    obtain ⟨options,nonempty,arity,all⟩ := step.2 l site
    refine ⟨options,nonempty,arity,fun k target => ?_⟩
    obtain ⟨shape,d,found,eq⟩ := all k target
    exact ⟨shape,d,List.mem_cons_of_mem _ found,eq⟩

-- Select any target from a certified call, with any realizable overlapping
-- arguments. That exact specialization has the required result shape and
-- is safe in the borrowed child frame, independently of other targets.
theorem dispatch {g : List Entry} (cert : Verified g) {e : Entry} (mem : e ∈ g)
    {l : Link} (site : l ∈ e.body.links) (k : Key) (target : k ∈ l.targets)
    (c : Caller) (h : Extent) (n : Nat) (q : Post)
    (call : callPre c l q h n) (fresh : ∀ i, c.high+n ≤ i → h i = 0)
    (vs : Nat → View) (args : Actuals c h l.args vs) :
    ∃ d ∈ g, d.key = k ∧ d.body.matchesResult l.signature.owns = true ∧
      ∃ child : Caller, child.arg = vs ∧ child.initial = h ∧ child.high = c.high+n ∧
        d.body.Pre child := by
  obtain ⟨sig,d,found,eq⟩ := ((member_safe cert mem).2 l site).2.2.2 k target
  obtain ⟨shape,safe⟩ := (member_safe cert found).1
  obtain ⟨child,a,b,hc⟩ := child_frame c h n l q call fresh vs args
  rw [eq,sig] at shape
  exact ⟨d,found,eq,shape,child,a,b,hc,safe child⟩

end VetFn

namespace VetFn
open VetAccess VetStorage

-- Normal executions of one route with arbitrary positive allocation sizes.
-- No liveness or ownership preconditions on the individual primitive steps:
-- those obligations come from the proof. Calls use the scalar / owner
-- abstraction. The theorem below justifies those summaries for every target.
inductive Finish (c : Caller) : Actions → Extent → Nat → Extent → Nat → Prop where
  | done : Finish c .done h n h n
  | use : Finish c rest h n final j → Finish c (.use p w rest) h n final j
  | alloc : 0 < m → Finish c rest (install h (c.high+n) m) (n+1) final j →
      Finish c (.alloc rest) h n final j
  | free : Select c h p v → Finish c rest (drop h v.id) n final j →
      Finish c (.free p rest) h n final j
  | later : Finish c rest h n before j → Select c before p v →
      Finish c (.later p rest) h n (drop before v.id) j
  | block : Finish c inner h n mid k → Finish c rest mid k final j →
      Finish c (.block inner rest) h n final j
  | scalarCall {l : Link} : l.signature.owns = false → Finish c rest h n final j →
      Finish c (.call l rest) h n final j
  | ownerCall {l : Link} : l.signature.owns = true → 0 < m →
      Finish c rest (install h (c.high+n) m) (n+1) final j →
      Finish c (.call l rest) h n final j

theorem postcondition {c : Caller} {a : Actions} {h final : Extent} {n j : Nat}
    (run : Finish c a h n final j) {q : Post} (pre : a.Pre c q h n) : q final j := by
  induction run generalizing q with
  | done => exact pre
  | use _ ih => exact ih pre.2
  | alloc pos _ ih => exact ih (pre.2 _ pos)
  | free sel _ ih => exact ih (pre _ sel).2.2
  | later _ sel ih => exact (ih pre _ sel).2.2
  | block _ _ a b => exact b (a pre)
  | scalarCall plain _ ih =>
    have k := pre.2
    simp only [plain, Bool.false_eq_true, ↓reduceIte] at k
    exact ih k
  | ownerCall owns pos _ ih =>
    have k := pre.2
    simp only [owns, ↓reduceIte] at k
    exact ih (k.2 _ pos)

inductive Route (a : Actions) (r : Result) : Routes → Prop where
  | here : Route a r (.path a r)
  | left : Route a r x → Route a r (.branch x y)
  | right : Route a r y → Route a r (.branch x y)

def Result.owned : Result → Bool
  | .scalar => false
  | .give _ => true

theorem route_safe {a : Actions} {r : Result} {b : Routes} (selected : Route a r b)
    (owns : Bool) (shape : b.matchesResult owns = true) (c : Caller) (safe : b.Pre c) :
    a.Pre c (requires c (terminal r)) c.initial 0 ∧
      r.owned = owns := by
  induction selected with
  | here => exact ⟨safe, by cases r <;> simp [Routes.matchesResult, Result.owned] at shape ⊢ <;> exact shape⟩
  | left _ ih => exact ih (Bool.and_eq_true_iff.mp shape).1 safe.1
  | right _ ih => exact ih (Bool.and_eq_true_iff.mp shape).2 safe.2

-- On every normal exit of the chosen child, its concrete final heap justifies
-- the parent's continuation. No extra allocation or copy is required:
-- install is a change of logical generation name in the proof.
theorem resume_parent {c child : Caller} {l : Link} {q : Post} {h : Extent} {n : Nat}
    (call : callPre c l q h n) (init : child.initial = h) (high : child.high = c.high+n)
    {b : Routes} (shape : b.matchesResult l.signature.owns = true) (safe : b.Pre child)
    {a : Actions} {r : Result} (selected : Route a r b) {final : Extent} {j : Nat}
    (run : Finish child a child.initial 0 final j) :
    match r with
    | .scalar => final = h ∧ q final n
    | .give p => ∀ v, Select child final p v → Whole final v ∧ drop final v.id = h ∧
        q (install h (c.high+n) v.len) (n+1) := by
  obtain ⟨pre,kind⟩ := route_safe selected _ shape child safe
  have post := postcondition run pre
  cases r with
  | scalar =>
    have same : final = h := Eq.trans post init
    exact ⟨same, import_scalar c l q h n call kind.symm final same⟩
  | give p =>
    intro v sel
    obtain ⟨new,whole,restore⟩ := post v sel
    rw [high] at new
    rw [init] at restore
    exact ⟨whole,restore,(import_result c l q h n call kind.symm final v new whole restore).1⟩

end VetFn
