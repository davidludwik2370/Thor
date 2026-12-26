import VetReplay
import ThorLink
import VetFn

/- Independent safety check on the *same* proposed body as the translation.
   A positive answer covers every append relocation policy, including policies
   that depend on data or on the history of the computation. A negative answer
   is not a finding. Restrict this certificate to closed buffer operations and literal guards.
   The output sink inspects scalars without retaining storage. -/
namespace ThorSafety
open ThorFlow ThorSemantics

abbrev Policy := String → World → Bool

-- Use only kernel-reducible operations. String.toNat? can execute in
-- #eval but cannot discharge a replay goal with decide +kernel.
def decimal (v : String) : Option Nat :=
  let xs := v.toList
  if xs.isEmpty || xs.length > 10 then none else
  xs.foldl (fun acc c =>
    if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then
      acc.map (fun n => 10*n + (c.toNat-48))
    else none) (some 0)

-- Only closed scalar initializers and literal guards can be taken as
-- effect-free here. Unsupported syntax has no successful execution.
def binding (slot : String → Nat) : Words → Cmd
  | ["return"] => stop (.returned [])
  | [x,":=",v] => match decimal v with
    | some n => if n < 2^31 then assign (slot x) .integer (.num n) else stop .rejected
    | none => stop .rejected
  | _ => stop .rejected

def constant : Words → Action Bool
  | ["true"] => done true
  | ["false"] => done false
  | _ => stop .rejected

def context (slot : String → Nat) (p : Policy) : Context where
  heap := ⟨slot,p,fun _ => done (),fun _ _ _ => done ()⟩
  effect := binding slot
  int := fun _ => stop .rejected
  test := constant
  init := fun _ => stop .rejected
  post := fun _ => stop .rejected
  label := fun _ => 0
  callback := fun _ => none

def binders : Body → List String
  | .memory (.fresh x _ _) | .memory (.borrow _ x) | .memory (.give _ x)
  | .memory (.windowed _ x ..) | .memory (.clone _ _ x) => [x]
  | .atom [x,":=",_] => [x]
  | .memory (.temporary k ..) => ["__temp_" ++ toString k]
  | .branch _ a b _ => binders a ++ binders b
  | .block b => binders b
  | .owner _ x _ b => x :: binders b
  | .seq a b | .scoped a b => binders a ++ binders b
  | _ => []

def accepted (r : Except Stop Unit × World) (post : World → Bool) : Bool :=
  match r with
  | (.ok _,t) => post t
  | _ => false

def advance (a : Cmd) (s : World) (post : World → Bool) := accepted (a s) post

theorem success (a : Cmd) (s : World) (post : World → Bool) (h : advance a s post) :
    ∃ t, a s = (.ok (),t) ∧ post t := by
  unfold advance accepted at h
  rcases eq : a s with ⟨r,t⟩
  rw [eq] at h
  cases r <;> simp_all

def step (slot : String → Nat) (op : ThorHeap.Op) (s : World) (post : World → Bool) :=
  let test := fun moveIt => advance (op.run (context slot (fun _ _ => moveIt)).heap false) s post
  match op with
  | .append .. => test false && test true
  | _ => test false

theorem one (slot : String → Nat) (p : Policy) (op : ThorHeap.Op) (s : World)
    (post : World → Bool) (h : step slot op s post) :
    ∃ t, op.run (context slot p).heap false s = (.ok (),t) ∧ post t := by
  apply success
  cases op <;> try exact h
  case append x n =>
    simp only [step,Bool.and_eq_true] at h
    cases hp : p x s
    · simpa only [advance,ThorHeap.Op.run,context,ThorHeap.grow,hp,ite_true,Bool.false_eq_true,ite_false] using h.1
    · simpa only [advance,ThorHeap.Op.run,context,ThorHeap.grow,hp,ite_true,Bool.false_eq_true,ite_false] using h.2
  all_goals contradiction

-- The two continuations separate a fall-through from a void return.
-- Both leave a scope, only a fall-through may execute its next statement.
abbrev Post := Bool → World → Bool

def exitOf (early : Bool) : Except Stop Unit :=
  if early then .error (.returned []) else .ok ()

def walk (slot : String → Nat) : Body → World → Post → Bool
  | .empty,s,k => k false s
  | .atom xs,s,k => if xs = ["return"] then k true s
      else advance (binding slot xs) s (k false)
  | .branch (.atom xs) a b other,s,k => match constant xs s with
    | (.ok true,t) => walk slot a t k
    | (.ok false,t) => if other then walk slot b t k else k false t
    | _ => false
  | .block b,s,k => walk slot b s k
  | .memory op,s,k => step slot op s (k false)
  | .seq a b,s,k => walk slot a s (fun early t => if early then k true t else walk slot b t k)
  | .scoped c b,s,k => walk slot b s (fun early t =>
      walk slot c t (fun leaves u => !leaves && k early u))
  | .owner _ x op b,s,k =>
    step slot op s (fun t => walk slot b t (fun early u =>
        advance (ThorHeap.cleanupSlot (slot x)) u (k early)))
  | _,_,_ => false

theorem trace (slot : String → Nat) (p : Policy) (fuel : Nat) (b : Body)
    (s : World) (k : Post) (h : walk slot b s k) :
    ∃ t early, b.run (context slot p) fuel false s = (exitOf early,t) ∧ k early t := by
  induction b generalizing s k <;> try simp only [walk] at h
  all_goals try contradiction
  case empty => exact ⟨s,false,rfl,h⟩
  case atom xs =>
    split at h
    · subst xs; exact ⟨s,true,rfl,h⟩
    · obtain ⟨t,e,k⟩ := success _ _ _ h
      exact ⟨t,false,e,k⟩
  case branch g a b other ia ib =>
    cases g <;> simp only [walk] at h <;> try contradiction
    rename_i xs
    change ∃ t early, choose (constant xs) _ _ s = (exitOf early,t) ∧ k early t
    cases eq : constant xs s with
    | mk r t =>
      cases r with
      | error => simp [eq] at h
      | ok v =>
        cases v <;> simp only [choose,ThorSemantics.bind,eq,ite_true,Bool.false_eq_true,ite_false] at h ⊢
        · cases other
          · exact ⟨t,false,rfl,by simpa using h⟩
          · exact ib t k (by simpa using h)
        · exact ia t k h
  case block b ih => exact ih s k h
  case memory op =>
    obtain ⟨t,e,hk⟩ := one slot p op s _ h
    exact ⟨t,false,e,hk⟩
  case seq a b ia ib =>
    obtain ⟨u,early,ha,hb⟩ := ia s _ h
    cases early
    · obtain ⟨v,r,eq,hk⟩ := ib u k hb
      exact ⟨v,r,by simp [Body.run,ThorSemantics.seq,ThorSemantics.bind,ha,exitOf,eq],hk⟩
    · exact ⟨u,true,by simp [Body.run,ThorSemantics.seq,ThorSemantics.bind,ha,exitOf],hb⟩
  case «scoped» c b ic ib =>
    obtain ⟨u,r,hb,hc⟩ := ib s _ h
    obtain ⟨v,q,eq,hk⟩ := ic u _ hc
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hk
    rw [hk.1] at eq
    exact ⟨v,r,by cases r <;> simp [Body.run,scope,hb,unwind,ThorSemantics.bind,eq,exitOf],hk.2⟩
  case owner i x op b ih =>
    obtain ⟨u,ho,hb⟩ := one slot p op s _ h
    obtain ⟨v,r,eq,hc⟩ := ih u _ hb
    obtain ⟨w,clean,hk⟩ := success _ _ _ hc
    change ThorHeap.cleanupSlot ((context slot p).heap.slot x) v = _ at clean
    exact ⟨w,r,by cases r <;> simp [Body.run,ThorSemantics.seq,ThorSemantics.bind,ho,scope,eq,unwind,clean,exitOf],hk⟩

-- Bound the optional replay before interpreting a single allocation.
-- Count both growth policies at each append. No blind success on exhaustion.
def cost : Body → Nat
  | .memory (.fresh _ n _) => n + 1
  | .atom [_,":=",_] | .atom ["return"] => 1
  | .branch (.atom _) a b _ => 1 + cost a + cost b
  | .block b => 1 + cost b
  | .memory (.append ..) => 2
  | .memory _ | .empty => 1
  | .owner _ x (.fresh y n _) b => if x = y then n + 2 + cost b else 4097
  | .owner _ x (.clone _ _ y) b => if x = y then 2 + cost b else 4097
  | .seq a b | .scoped a b => cost a + cost b
  | _ => 4097

def growth : Body → Nat
  | .memory (.append ..) => 1
  | .owner _ _ _ b | .block b => growth b
  | .seq a b | .scoped a b | .branch _ a b _ => growth a + growth b
  | _ => 0

-- A clone never increases the length of the captured view. The sum of
-- fresh lengths and executed appends bounds each individual copy.
def copies : Body → Nat
  | .memory (.clone ..) => 1
  | .owner _ _ (.clone ..) b => 1 + copies b
  | .owner _ _ _ b | .block b => copies b
  | .seq a b | .scoped a b | .branch _ a b _ => copies a + copies b
  | _ => 0

def clean (s : World) := s.heap.live.all (· == false)
def certificate (b : Body) :=
  decide (cost b ≤ 4096) && decide (growth b ≤ 12) &&
  decide (cost b * (copies b + 1) * 2 ^ growth b ≤ 4096) &&
  decide (binders b).Nodup && walk (binders b).idxOf b {} (fun _ => clean)

-- A call named clone is insufficient. Resolve every reachable or
-- syntactically present clone dependency to its exact checked fn body.
def callees : Body → List String
  | .memory (.clone _ f _) => [f]
  | .owner _ _ (.clone _ f _) b => f :: callees b
  | .owner _ _ _ b | .block b => callees b
  | .seq a b | .scoped a b | .branch _ a b _ => callees a ++ callees b
  | _ => []

def effectOf (p : ThorLink.Procedure) : Option VetFn.Body :=
  match p.code with
  | .cloneResult x k =>
    if !p.declaration && !p.dependent && p.heading == ["fn","(",x,":","[","]","int",")","->","[","]","int"] &&
        p.scratch == some k then
      some (.use (.input 0) false (.alloc (.give (.owned 0))))
    else none
  | _ => none

def pureCalls (fs : List ThorLink.File) (b : Body) :=
  (callees b).all fun name =>
    match (ThorLink.lookup fs ("main",name)).bind effectOf with
    | some effects => VetFn.check [] 0 effects
    | none => false

theorem calls_safe {fs b} (h : pureCalls fs b) {name} (called : name ∈ callees b) :
    ∃ p effects, ThorLink.lookup fs ("main",name) = some p ∧
      effectOf p = some effects ∧ ∀ c : VetFn.Caller, VetFn.Pre c c.initial 0 effects := by
  have ok := List.all_eq_true.mp h name called
  cases r : ThorLink.lookup fs ("main",name) with
  | none => simp [r] at ok
  | some p =>
    cases e : effectOf p with
    | none => simp [r,e] at ok
    | some a => exact ⟨p,a,rfl,e,VetFn.safe_for_all_callers a (by simpa [r,e] using ok)⟩

def entry (fs : List ThorLink.File) :=
  match ThorLink.lookup fs ("main","main") with
  | none => false
  | some f => !f.declaration && certificate f.code && pureCalls fs f.code

theorem translated (b : Body) (h : certificate b) (p : Policy) (fuel : Nat) :
    ∃ t early, b.run (context (binders b).idxOf p) fuel true {} = (exitOf early,t) ∧ clean t := by
  rw [ThorFlow.body]
  simp only [certificate,Bool.and_eq_true] at h
  exact trace _ p fuel _ _ _ h.2

theorem linked (us : List ThorLink.Bundle) (m : Mode) (root : String)
    (ok : ThorLink.Linked us m root) (h : entry (us.map ThorLink.Bundle.file))
    (p : Policy) (fuel : Nat) :
    ∃ f t early, ThorLink.lookup (us.map ThorLink.Bundle.file) ("main","main") = some f ∧
      f.code.run (context (binders f.code).idxOf p) fuel true {} = (exitOf early,t) ∧ clean t ∧
      ∀ name ∈ callees f.code, ∃ callee effects,
        ThorLink.lookup (us.map ThorLink.Bundle.file) ("main",name) = some callee ∧
        effectOf callee = some effects ∧ ∀ c : VetFn.Caller, VetFn.Pre c c.initial 0 effects := by
  obtain ⟨f,he,_⟩ := (ThorLink.entry us m root ok).2
  simp only [entry,he,Bool.and_eq_true] at h
  obtain ⟨t,early,eq,c⟩ := translated f.code h.1.2 p fuel
  exact ⟨f,t,early,he,eq,c,fun _ mem => calls_safe h.2 mem⟩

-- A second interpretation on exactly the same slots. Never approximate an
-- operation missing from VetReplay (notably growth) by a no-op. Literal
-- guards have one reachable arm. A return leaves every registered scope.
def projectOp (slot : String → Nat) : ThorHeap.Op → Option VetReplay.Program
  | .fresh x n false => some (.act (.make (slot x) n))
  | .borrow x y => some (.act (.slice (slot y) (slot x) 0 none))
  | .windowed x y a b => some (.act (.slice (slot y) (slot x) a (some b)))
  | .read x i | .write x i _ => some (.act (.touch (slot x) i))
  | .drop x => some (.act (.free (slot x)))
  | .clone x _ y => some (.cloneView (slot y) (slot x))
  | _ => none

def projectBody (slot : String → Nat) : Body → Option VetReplay.Program
  | .empty => some .done
  | .atom ["return"] => some .leave
  | .atom [_,":=",v] => if (decimal v).isSome then some .done else none
  | .memory op => projectOp slot op
  | .owner _ x op b => do
      let init ← projectOp slot op
      return .seq init (.unwind (slot x) (← projectBody slot b))
  | .scoped (.memory (.drop x)) b => do
      return .unwind (slot x) (← projectBody slot b)
  | .block b => projectBody slot b
  | .branch (.atom ["true"]) a _ _ => projectBody slot a
  | .branch (.atom ["false"]) _ b other => if other then projectBody slot b else some .done
  | .seq a b => do return .seq (← projectBody slot a) (← projectBody slot b)
  | _ => none

def vetProjection (fs : List ThorLink.File) : Option VetReplay.Program := do
  let f ← ThorLink.lookup fs ("main","main")
  projectBody (binders f.code).idxOf f.code

def joint (fs : List ThorLink.File) : Bool :=
  entry fs && match vetProjection fs with
    | some program => VetReplay.checks program
    | none => false

-- Demand a real execution, not just equivalence of two failed executions.
-- All three judgments refer to a single linked source, target and mode.
theorem transfer (us : List ThorLink.Bundle) (m : Mode) (root : String)
    (ok : ThorLink.Linked us m root) (h : joint (us.map ThorLink.Bundle.file))
    (p : Policy) (fuel depth : Nat) :
    let fs := us.map ThorLink.Bundle.file
    ∃ f program t early, ThorLink.lookup fs ("main","main") = some f ∧
      projectBody (binders f.code).idxOf f.code = some program ∧
      VetReplay.Guarantee program ∧ clean t ∧
      (∀ name ∈ callees f.code, ∃ callee effects,
        ThorLink.lookup fs ("main",name) = some callee ∧
        effectOf callee = some effects ∧ ∀ c : VetFn.Caller, VetFn.Pre c c.initial 0 effects) ∧
      ∀ dst, ThorLink.execute fs (fun _ _ _ => context (binders f.code).idxOf p)
        dst fuel (depth+1) ("main","main") [] {} = (exitOf early,t) := by
  obtain ⟨accepted,proof⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨f,t,early,hf,eq,clear,calls⟩ := linked us m root ok accepted p fuel
  simp only [vetProjection,hf,Option.bind_eq_bind,Option.bind] at proof
  split at proof
  · rename_i program he
    refine ⟨f,program,t,early,hf,he,VetReplay.checked program proof,clear,calls,?_⟩
    intro dst
    simp only [ThorLink.execute,hf]
    cases dst
    · rw [ThorFlow.body] at eq
      exact eq
    · exact eq
  · contradiction
end ThorSafety
