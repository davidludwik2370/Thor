import ThorIdentity

/- Checked calls with fully specialized formal types. Resolution constructs
the *ordered* argument plan. Origin is the source evaluation ordinal, not
the destination slot. A missing default and an empty variadic tail differ.
Require a unique match or a unique minimum cost for the scalar rules.
The producer is responsible for
the complete candidate templates and the identity of their binders. -/
namespace ThorDispatch
open ThorIdentity

structure Formal where
  name : String
  ty : TypeTerm
  fallback : Option String
  variadic : Bool
  deriving DecidableEq

structure Actual where
  label : Option String
  ty : TypeTerm
  deriving DecidableEq

structure Candidate where
  identity : String
  parameters : List Formal
  results : TypeTerm
  deriving DecidableEq

inductive Source where
  | supplied (ordinals : List Nat)
  | defaulted (identity : String)
  deriving DecidableEq

structure Choice where
  callee : Candidate
  slots : List Source
  deriving DecidableEq

def route (params : List Formal) (index : Nat) (a : Actual) : Option Nat :=
  match a.label with
  | some name =>
    match params.zipIdx.filter (fun p => p.1.name == name) with
    | [(_,i)] => some i
    | _ => none
  | none =>
    if index < params.length then some index else do
      let last ← params.getLast?
      guard last.variadic
      return params.length - 1

-- Assignment to a positional callback type forgets the spelling of the
-- procedure's input labels. Keep the output labels, order and convention.
def positional : TypeTerm → TypeTerm
  | .field _ t ts => .field "" t (positional ts)
  | t => t

def positionalCallable : TypeTerm → TypeTerm
  | .header k 1 (.field "params" ps rest) =>
      if k.startsWith "fn/" || k.startsWith "proc/" then
        .header k 1 (.field "params" (positional ps) rest)
      else .header k 1 (.field "params" ps rest)
  | t => t

def accepts (expected actual : TypeTerm) : Bool :=
  decide (actual = expected ∨ positionalCallable actual = positionalCallable expected)

theorem positional_signature (k l : String) (ps qs r s : TypeTerm)
    (h : accepts (.header k 1 (.field "params" ps r)) (.header l 1 (.field "params" qs s))) :
    k = l ∧ r = s ∧ positional ps = positional qs := by
  simp only [accepts,decide_eq_true_eq,positionalCallable] at h
  split at h <;> split at h <;> simp_all <;> grind

def slot (args : List (Actual × Nat)) (p : Formal) : Option Source := do
  guard (args.all fun (a,_) => accepts p.ty a.ty)
  if p.variadic then
    guard (args.all fun (a,_) => a.label.isNone)
    return .supplied (args.map Prod.snd)
  match args with
  | [] => return .defaulted (← p.fallback)
  | [(_,i)] =>
      guard (!((p.fallback.getD "").startsWith ":> "))
      return .supplied [i]
  | _ => none

theorem automatic_omitted (p : Formal) (x : Actual × Nat)
    (h : p.variadic = false) (a : (p.fallback.getD "").startsWith ":> " = true) :
    slot [x] p = none := by
  simp [slot,guard,h,a]

def attempt (args : List Actual) (c : Candidate) : Option Choice := do
  let params := c.parameters
  guard ((params.dropLast).all fun p => !p.variadic)
  guard (args.zipIdx.all fun (a,i) => (route params i a).isSome)
  let slots ← params.zipIdx.mapM fun (p,j) =>
    slot (args.zipIdx.filter fun (a,i) => route params i a == some j) p
  return ⟨c,slots⟩

def resolve (args : List Actual) (candidates : List Candidate) : Option Choice :=
  match candidates.filterMap (attempt args) with
  | [one] => some one
  | _ => none

def agrees (argsA argsB : List Actual) (src dst : List Candidate) : Bool :=
  match resolve argsA src, resolve argsB dst with
  | some x, some y => decide (x = y)
  | _, _ => false

theorem unique (args : List Actual) (cs : List Candidate) (x : Choice)
    (h : resolve args cs = some x) : cs.filterMap (attempt args) = [x] := by
  unfold resolve at h
  split at h <;> simp_all

theorem identity (a b : List Actual) (cs ds : List Candidate)
    (ok : agrees a b cs ds = true) :
    ∃ x, cs.filterMap (attempt a) = [x] ∧ ds.filterMap (attempt b) = [x] := by
  unfold agrees at ok
  split at ok
  · rename_i x y hx hy
    simp at ok
    subst y
    exact ⟨x,unique a cs x hx,unique b ds x hy⟩
  · contradiction

theorem no_duplicate (p : Formal) (a b : Actual × Nat) (rest : List (Actual × Nat))
    (h : p.variadic = false) : slot (a :: b :: rest) p = none := by
  simp [slot,h,guard]

theorem ordered_tail (p : Formal) (as : List (Actual × Nat)) (h : p.variadic = true)
    (s : Source) (ok : slot as p = some s) : s = .supplied (as.map Prod.snd) := by
  simp [slot,h,guard] at ok
  split at ok <;> first | contradiction | skip
  split at ok <;> first | contradiction | skip
  exact (Option.some.inj ok).symm


-- Reinstantiate a proposed candidate from its original declaration. A
-- result-only binder needs a checked query, it cannot be chosen by the
-- producer. Only supplied arguments can fix a polymorphic input.
-- A length expression can depend on a binding without introducing it.
-- Keep it in the dependency check, but never infer a key by solving the
-- expression backwards (even when it happens to have just one solution).
def typeKeys (bindersOnly : Bool) : TypeTerm → List String
  | .variable k => [k]
  | .sized k t => k :: typeKeys bindersOnly t
  | .computed x t => (if bindersOnly then [] else x.keys) ++ typeKeys bindersOnly t
  | .alias _ t | .promoted t | .named _ _ t | .fixed _ t | .header _ _ t
  | .structureOf t | .tagged t | .inlineBuffer _ t => typeKeys bindersOnly t
  | .represented _ _ a b | .indexed a b | .bits a b | .specialization a b
  | .field _ a b | .enumeration a b => typeKeys bindersOnly a ++ typeKeys bindersOnly b
  | _ => []

def variables := typeKeys false

-- After canonicalization a remaining expression is either open or
-- invalid. A negative closed constant has no free keys but is still invalid.
def instantiated : TypeTerm → Bool
  | .variable _ | .sized .. | .computed .. => false
  | .fixed n t => fitsLength n && instantiated t
  | .alias _ t | .promoted t | .named _ _ t | .header _ _ t
  | .structureOf t | .tagged t | .inlineBuffer _ t => instantiated t
  | .represented _ _ a b | .indexed a b | .bits a b | .specialization a b
  | .field _ a b | .enumeration a b => instantiated a && instantiated b
  | _ => true

theorem instantiated_closed (t : TypeTerm) (ok : instantiated t = true) :
    variables t = [] := by
  induction t <;> simp_all [instantiated, variables, typeKeys]

structure Query where
  binder : String
  argument : Nat
  inputs : List (Bool × TypeTerm)
  deriving DecidableEq

structure Instance where
  template : Candidate
  substitutions : List (String × TypeTerm)
  constraints : List (Nat × TypeTerm)
  queries : List Query
  rigid : Bool

def Instance.env (s : Instance) : Env := fun key =>
  s.substitutions.lookup key

def Instance.derive (s : Instance) : Candidate :=
  { s.template with
    parameters := s.template.parameters.map fun p => {p with ty := canonical s.env p.ty}
    results := canonical s.env s.template.results }

def supplied (args : List Actual) (c : Candidate) (index : Nat) : List TypeTerm :=
  args.zipIdx.filterMap fun (a,i) =>
    if route c.parameters i a == some index then some a.ty else none

def components (env : Env) (q : Bool × TypeTerm) : Option (List TypeTerm) := do
  let ty := canonical env q.2
  if !q.1 then return [ty]
  let fields ← memberFields (← record ty)
  return fields.map Prod.snd

def packNames (fs : List (String × TypeTerm)) : List (String × TypeTerm) :=
  fs.zipIdx.map fun ((name,t),i) =>
    (if name == "" || name == "_" then "v" ++ toString i else name,t)

def rowType (fields : List (String × TypeTerm)) : TypeTerm :=
  fields.foldr (fun (k,t) rest => .field k t rest) .empty

def pack (results : TypeTerm) : Option TypeTerm := do
  match ← memberFields results with
  | [] => none
  | [(_,ty)] => return ty
  | xs =>
    let fs := packNames xs
    guard (decide (fs.map Prod.fst).Nodup)
    return .structureOf (rowType fs)

theorem preserve_fields (xs : List (String × TypeTerm)) :
    memberFields (rowType xs) = some xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases a
    simp only [rowType,List.foldr_cons,memberFields] at *
    rw [ih]; rfl

theorem single_result (k : String) (t : TypeTerm) :
    pack (.field k t .empty) = some t := by rfl

theorem no_result : pack .empty = none := by rfl

theorem packed (x y : String × TypeTerm) (ys : List (String × TypeTerm))
    (h : ((packNames (x::y::ys)).map Prod.fst).Nodup) :
    pack (rowType (x::y::ys)) = some (.structureOf (rowType (packNames (x::y::ys)))) := by
  unfold pack
  rw [preserve_fields]
  simp [guard,h]

def queryResult (s : Instance) (q : Query) (args : List Actual) : Bool :=
  match supplied args s.template q.argument with
  | [.header k 1 (.field "params" ps (.field "results" rs .empty))] =>
    match memberFields ps, q.inputs.mapM (components s.env), pack rs with
    | some xs, some patterns, some out => (k.startsWith "proc/" || k.startsWith "fn/") &&
       decide (xs.map Prod.snd = patterns.flatten ∧ s.env q.binder = some out)
    | _,_,_ => false
  | _ => false

-- An instantiated generic input is determined even for a losing overload.
-- Otherwise a fabricated substitution could make an ambiguous call unique.
def driven (s : Instance) (args : List Actual) : Bool :=
  s.rigid || s.template.parameters.zipIdx.all fun (p,i) =>
    (variables p.ty).isEmpty ||
    (supplied args s.template i).all (accepts (canonical s.env p.ty))

theorem determined (s : Instance) (as : List Actual) (h : driven s as) (free : s.rigid = false)
    (p : Formal) (i : Nat) (atSlot : (p,i) ∈ s.template.parameters.zipIdx)
    (openTy : (variables p.ty).isEmpty = false) (x : TypeTerm) (arg : x ∈ supplied as s.template i) :
    accepts (canonical s.env p.ty) x := by
  simp only [driven,free,Bool.false_or,List.all_eq_true] at h
  have holds := h (p,i) atSlot
  simp only [openTy,Bool.false_or,List.all_eq_true] at holds
  exact holds x arg

def Instance.valid (s : Instance) (args : List Actual) : Bool :=
  let keys := s.substitutions.map Prod.fst
  let inputs := s.template.parameters.zipIdx.flatMap fun (p,i) =>
    if (supplied args s.template i).isEmpty then [] else typeKeys true p.ty
  let allowed := inputs ++ s.queries.map Query.binder ++ s.constraints.flatMap (typeKeys true ∘ Prod.snd)
  driven s args && decide keys.Nodup && s.substitutions.all (fun (k,t) =>
    allowed.contains k && instantiated t) &&
  (if s.rigid then keys.isEmpty else
    instantiated s.derive.results &&
      s.derive.parameters.all fun p => instantiated p.ty) &&
  s.constraints.all (fun (i,t) => decide (supplied args s.template i = [canonical s.env t])) &&
  s.queries.all (fun q => queryResult s q args)

def checked (a b : List Actual) (ls rs : List Instance) (cs ds : List Candidate) : Bool :=
  ls.all (·.valid a) && rs.all (·.valid b) &&
  decide (ls.map Instance.derive = cs ∧ rs.map Instance.derive = ds) &&
  agrees a b cs ds

theorem selected_instances (a b : List Actual) (ls rs : List Instance) (cs ds : List Candidate)
    (h : checked a b ls rs cs ds) :
    (∀ s ∈ ls, s.valid a = true) ∧ (∀ s ∈ rs, s.valid b = true) ∧
    ∃ choice, (ls.map Instance.derive).filterMap (attempt a) = [choice] ∧
              (rs.map Instance.derive).filterMap (attempt b) = [choice] := by
  simp only [checked,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨l,r⟩,⟨rfl,rfl⟩⟩,ok⟩
  exact ⟨l,r,identity _ _ _ _ ok⟩

theorem query_exact (s : Instance) (q : Query) (args : List Actual) (ok : queryResult s q args) :
    ∃ k ps rs result, supplied args s.template q.argument =
      [.header k 1 (.field "params" ps (.field "results" rs .empty))] ∧
      pack rs = some result ∧ s.env q.binder = some result := by
  unfold queryResult at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨_,_,_,_,by assumption,by assumption,ok.2.2⟩

-- The generic binder belongs to the actual procedure, not to the callee.
-- Specializing one occurrence does not mutate its other uses.
structure Callback where
  formal : TypeTerm
  substitutions : List (String × TypeTerm)

def callbackInputs : TypeTerm → List String
  | .header _ 1 (.field "params" ps _) => typeKeys true ps
  | _ => []

def Callback.valid (c : Callback) (actual : Actual) : Bool :=
  let env := fun k => c.substitutions.lookup k
  let keys := c.substitutions.map Prod.fst
  decide keys.Nodup &&
    c.substitutions.all (fun (k,t) => (callbackInputs c.formal).contains k && instantiated t) &&
    decide (canonical env c.formal = actual.ty) &&
    (if keys.isEmpty then true else instantiated actual.ty)

def instances (as : List Actual) (cs : List Callback) : Bool :=
  decide (as.length = cs.length) && (cs.zip as).all (fun (c,a) => c.valid a)

theorem instantiated_callback (c : Callback) (actual : Actual) (h : c.valid actual) :
    canonical (fun k => c.substitutions.lookup k) c.formal = actual.ty := by
  simp only [Callback.valid,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.2

theorem callback_bound (c : Callback) (a : Actual) (ok : c.valid a)
    (k : String) (t : TypeTerm) (bound : (k,t) ∈ c.substitutions) :
    k ∈ callbackInputs c.formal ∧ variables t = [] := by
  simp only [Callback.valid,Bool.and_eq_true,List.all_eq_true] at ok
  have both := ok.1.1.2 (k,t) bound
  exact ⟨by simpa using both.1, instantiated_closed t both.2⟩

def call (a b : List Actual) (xs ys : List Callback) (ls rs : List Instance)
    (cs ds : List Candidate) : Bool :=
  instances a xs && instances b ys && checked a b ls rs cs ds

theorem resolved_call (a b : List Actual) (xs ys : List Callback) (ls rs : List Instance)
    (cs ds : List Candidate) (h : call a b xs ys ls rs cs ds) :
    ∃ choice, (ls.map Instance.derive).filterMap (attempt a) = [choice] ∧
              (rs.map Instance.derive).filterMap (attempt b) = [choice] := by
  simp only [call,Bool.and_eq_true] at h
  exact (selected_instances _ _ _ _ _ _ h.2).2.2

-- Closed scalar overloads. Every candidate has the same number of
-- supplied arguments. This lets us subtract each score from a common
-- constant and minimize squared distances. There is no bonus for an
-- omitted argument or a variadic slot in this fragment.
def integral (name : String) : Bool :=
  ["int","uint","uintptr","rune","u8","u16","u32","u64","u128","i8","i16","i32","i64","i128"].contains name

def fits (n : Int) (ty : TypeTerm) : Bool :=
  match ty with
  | .atom name w _ =>
    integral name && decide (0 < w) &&
      (if name.startsWith "u" then decide (0 ≤ n ∧ n < (2:Int)^(8*w))
       else let bound := (2:Int)^(8*w-1)
            decide (-bound ≤ n ∧ n < bound))
  | _ => false

def coerce (a : Actual) (literal : Option Int) (p : Formal) : Option (Actual × Nat) := do
  guard (!p.variadic && p.fallback.isNone)
  match literal with
  | none => guard (accepts p.ty a.ty); return (a,0)
  | some n =>
    guard (fits n p.ty)
    match a.ty with
    | .atom "int" _ _ => return ({a with ty := p.ty},if p.ty == a.ty then 1 else 4)
    | _ => none

theorem ranked_literal (a : Actual) (n : Int) (p : Formal) (b : Actual) (k : Nat)
    (h : coerce a (some n) p = some (b,k)) :
    fits n p.ty ∧ b.ty = p.ty ∧ (k = 1 ∨ k = 4) := by
  simp only [coerce,guard,Option.bind_eq_bind,Option.bind] at h
  split at h <;> simp_all
  split at h <;> simp_all
  split at h <;> simp_all
  grind

def tax (s : Instance) : Nat :=
  if s.rigid || s.template.parameters.all (fun p => (variables p.ty).isEmpty) then 0
  else if s.constraints.isEmpty then 2 else 1

def scored (as : List Actual) (values : List (Option Int)) (s : Instance) : Option (Choice × Nat) := do
  let c := s.derive
  guard (as.length == values.length && as.length == c.parameters.length)
  let slots ← as.zipIdx.mapM fun (a,i) => do
    let j ← route c.parameters i a
    let p ← c.parameters[j]?
    let val ← values[i]?
    coerce a val p
  let choice ← attempt (slots.map Prod.fst) c
  return (choice, (slots.map Prod.snd).sum + tax s)

def best (xs : List (Choice × Nat)) : List (Choice × Nat) :=
  xs.filter fun x => xs.all fun y => x.2 ≤ y.2

def winner (xs : List (Choice × Nat)) : Option Choice :=
  match best xs with
  | [(one,_)] => some one
  | _ => none

theorem minimum (xs : List (Choice × Nat)) (c : Choice) (h : winner xs = some c) :
    ∃ k, (c,k) ∈ xs ∧ (∀ y ∈ xs, k ≤ y.2) ∧ best xs = [(c,k)] := by
  unfold winner at h
  split at h
  · rename_i x k eq
    cases h
    have mem : (c,k) ∈ best xs := by rw [eq]; simp
    simp only [best,List.mem_filter,List.all_eq_true,decide_eq_true_eq] at mem
    exact ⟨k,mem.1,mem.2,eq⟩
  · contradiction

def ranked (v w : List (Option Int)) (a b : List Actual) (xs ys : List Callback)
    (ls rs : List Instance) (cs ds : List Candidate) : Bool :=
  decide (v = w) && instances a xs && instances b ys &&
  ls.all (·.valid a) && rs.all (·.valid b) &&
  decide (ls.map Instance.derive = cs ∧ rs.map Instance.derive = ds) &&
  match winner (ls.filterMap (scored a v)), winner (rs.filterMap (scored b w)) with
  | some l, some r => decide (l = r)
  | _,_ => false

theorem ranked_resolution (v w a b xs ys ls rs cs ds)
    (h : ranked v w a b xs ys ls rs cs ds = true) :
    ∃ c l r, best (ls.filterMap (scored a v)) = [(c,l)] ∧
             best (rs.filterMap (scored b w)) = [(c,r)] := by
  simp only [ranked,Bool.and_eq_true] at h
  have eq := h.2
  split at eq
  · rename_i x y hx hy
    obtain ⟨l,_,_,one⟩ := minimum _ _ hx
    obtain ⟨r,_,_,two⟩ := minimum _ _ hy
    simp only [decide_eq_true_eq] at eq
    exact ⟨x,l,r,one,eq.symm ▸ two⟩
  · contradiction

-- The source uses membership of canonical types. Odin evaluates a
-- disjunction of equalities, or a conjunction of inequalities.
structure TypeGuard where
  binder : String
  negative : Bool
  allowed : List TypeTerm
  deriving DecidableEq

def typeChain (negative : Bool) (actual : TypeTerm) : List TypeTerm → Bool
  | [] => negative
  | t :: rest =>
    if negative then decide (actual ≠ t) && typeChain negative actual rest
    else decide (actual = t) || typeChain negative actual rest

theorem type_chain (negative : Bool) (x : TypeTerm) (ts : List TypeTerm) :
    typeChain negative x ts = (decide (x ∈ ts) != negative) := by
  induction ts with
  | nil => cases negative <;> simp [typeChain]
  | cons y ys ih =>
    cases negative <;> by_cases he : x = y <;> simp_all [typeChain]

def admissible (s : Instance) (g : TypeGuard) : Bool :=
  (s.env g.binder).isSome && !g.allowed.isEmpty && g.allowed.all fun t => (variables t).isEmpty

def holds (target : Bool) (s : Instance) (g : TypeGuard) : Bool :=
  match s.env g.binder with
  | none => false
  | some actual =>
    let ts := g.allowed.map (canonical s.env)
    if target then typeChain g.negative actual ts else decide (actual ∈ ts) != g.negative

theorem holds_exact (s : Instance) (g : TypeGuard) : holds true s g = holds false s g := by
  simp only [holds]
  cases s.env g.binder <;> simp [type_chain]

def gated (target : Bool) (cs : List (List TypeGuard)) (ss : List Instance) :=
  ((ss.zip cs).filter fun (s,gs) => gs.all (holds target s)).map Prod.fst

theorem gate_exact (cs : List (List TypeGuard)) (ss : List Instance) :
    gated true cs ss = gated false cs ss := by
  have eq : holds true = holds false := by funext s g; exact holds_exact s g
  simp [gated,eq]

-- Check every specialization *before* filtering. A losing candidate must
-- not be removed by supplying a fictitious type for its binder.
def eligible (args : List Actual) (cs : List (List TypeGuard)) (ss : List Instance) : Bool :=
  cs.length == ss.length && ss.all (·.valid args) &&
  (ss.zip cs).all fun (s,gs) => gs.all (admissible s)

def conditional (left right : List (List TypeGuard)) (a b : List Actual) (xs ys : List Callback)
    (ls rs : List Instance) (cs ds : List Candidate) : Bool :=
  let l := gated false left ls
  let r := gated true right rs
  decide (left = right) && eligible a left ls && eligible b right rs &&
  decide (ls.map Instance.derive = cs ∧ rs.map Instance.derive = ds) &&
  call a b xs ys l r (l.map Instance.derive) (r.map Instance.derive)

theorem guarded_selection (left right a b xs ys ls rs cs ds)
    (h : conditional left right a b xs ys ls rs cs ds = true) :
    left = right ∧ (∀ s ∈ ls, s.valid a = true) ∧ (∀ s ∈ rs, s.valid b = true) ∧
    ∃ c, ((gated false left ls).map Instance.derive).filterMap (attempt a) = [c] ∧
         ((gated false right rs).map Instance.derive).filterMap (attempt b) = [c] := by
  simp only [conditional,eligible,call,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  exact ⟨h.1.1.1.1,h.1.1.1.2.1.2,h.1.1.2.1.2, by
    rw [← gate_exact right]
    exact (selected_instances _ _ _ _ _ _ h.2.2).2.2⟩

def scalarCallback (ty : TypeTerm) (word : Nat) : Bool :=
  let integer := TypeTerm.atom "int" word word
  match ty with
  | .header k 1 (.field "params" (.field _ x .empty)
          (.field "results" (.field _ y .empty) .empty)) =>
    k.startsWith "fn/" && decide (x = integer ∧ y = integer)
  | _ => false

end ThorDispatch

/- A capability belongs to a lexical place. The slot of a copied record is
independent of its source, but copying a slice field also copies a path to
its backing. An edge forwards one such restriction, including a call edge
from the actual to the selected formal. Explicit writable formals are
demands even when the body does not store through them. -/
namespace ThorAccess
structure Graph where
  protectedPaths : List String
  transfers : List (String × String)
  writes : List String

inductive Restricted (g : Graph) : String → Prop where
  | root {x} : x ∈ g.protectedPaths → Restricted g x
  | via {x y} : Restricted g x → (x,y) ∈ g.transfers → Restricted g y

-- Any closed upper bound suffices, including in mutually recursive calls.
-- No number of rounds of forward propagation is assumed.
def check (g : Graph) (marked : List String) : Bool :=
  g.protectedPaths.all (marked.contains ·) &&
  g.transfers.all (fun e => !marked.contains e.1 || marked.contains e.2) &&
  g.writes.all (fun x => !marked.contains x)

theorem write_allowed {g : Graph} {marked : List String} (ok : check g marked = true)
    {x} (write : x ∈ g.writes) : ¬ Restricted g x := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
    Bool.or_eq_true] at ok
  have cover : ∀ y, Restricted g y → y ∈ marked := by
    intro y h
    induction h with
    | root r => exact ok.1.1 _ r
    | via _ e ih =>
      rcases ok.1.2 _ e with h | h
      · simp [ih] at h
      · exact h
  intro h
  have clear := ok.2 _ write
  simp [cover _ h] at clear

end ThorAccess
