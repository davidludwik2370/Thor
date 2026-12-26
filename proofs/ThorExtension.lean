import ThorExtensionSelect

/- Core 4. Extension selection after resolution and value capture.
   expand defines the semantics on Thor statements. emit builds Odin
   instructions directly. Neither consumes the other's decision or output. -/
namespace ThorExtension
open ThorTyped

inductive Surface where
  | core (b : Flow.Stmt)
  | tail (value : Source.Expr)
  | sequence (first next : Surface)
  | branch (guard : Source.Expr) (yes no : Surface)
  | loop (label : Nat) (guard : Source.Expr) (body post : Surface)
  | deferAt (site : Site) (cleanup rest : Surface)
  | borrow (site : Site) (slot : Nat) (key : Key) (write : Bool) (body : Surface)
  | require (site : Site) (g : Gate) (body : Surface)
  | whenEq (value pattern : Nat) (yes no : Surface)
  | orPanic (site : Site) (success : Source.Expr) (body : Surface)
  | fallback (success : Source.Expr) (payload alternative : Surface)
  | compute (r : ThorSemantics.Request) (x : ThorPhase.Input)
  | scalarResult (site : Site) (r : ThorSemantics.Request) (op : Helper)
  | withOwner (site : Site) (slot : Nat) (op : Helper) (body : Surface)
  | invoke (site : Site) (r : Request) (ds : List Decl) (arg : Source.Expr)
      (out : Key) (rest : Surface)

def pair (f : α → α → α) (a b : Option α) : Option α := do
  let x ← a
  let y ← b
  return f x y

-- The result owns a logical slot. Transfer clears the slot, so cleanup
-- releases only a still-bound owner. A trap still checks the continuation.
def owner (p : Site) (slot : Nat) (r : Result) (body : Option Flow.Stmt) : Option Flow.Stmt :=
  match r with
  | .invalid => none
  | .trap => body.map (.series (.panicAt p) ·)
  | .data ns => body.map fun b =>
      .series (.heap p (.create slot ns)) (.deferAt p (.heap p (.release slot true)) b)

def allocate (p : Site) (slot : Nat) (r : Result) (body : Option Flow.Instr) : Option Flow.Instr :=
  match r with
  | .invalid => none
  | .trap => body.map (.block (.abortAt p) ·)
  | .data ns => body.map fun b =>
      .block (.mutate p (.create slot ns)) (.protect p b (.mutate p (.release slot true)))

def expand (c : Config) : Surface → Option Flow.Stmt
  | .core b => some b
  | .tail x => some (.returnVal x)
  | .sequence a b => pair .series (expand c a) (expand c b)
  | .branch g a b => pair (.branch g) (expand c a) (expand c b)
  | .loop l g b j => pair (.loop l g) (expand c b) (expand c j)
  | .deferAt p d b => pair (.deferAt p) (expand c d) (expand c b)
  | .borrow p x k w b => (expand c b).map (.borrow p x k w)
  | .require p g b => if p.ok && gate c g then expand c b else none
  | .whenEq x n a b => if x = n then expand c a else expand c b
  | .orPanic p g b => (expand c b).map (.branch g · (.panicAt p))
  | .fallback g a b => pair (.branch g) (expand c a) (expand c b)
  | .compute r x => (phase r x).map .returnVal
  | .scalarResult p r h =>
    match byDemand r,expect c h with
    | .reject,_ => none
    | _,.data [n] => some (.returnVal (.integer n))
    | .runtime,.trap => some (.panicAt p)
    | _,_ => none
  | .withOwner p x h b => owner p x (expect c h) (expand c b)
  | .invoke p r ds arg dst b => (resolve c r ds).bind fun d =>
      (expand c b).map (.call p d.key [d.param] [arg] d.body dst)

def emit (c : Config) : Surface → Option Flow.Instr
  | .core b => some (Flow.compile (lower c) b)
  | .tail x => some (.snapshot (lower c x))
  | .sequence a b => pair .block (emit c a) (emit c b)
  | .branch g a b => pair (.test (lower c g)) (emit c a) (emit c b)
  | .loop l g b j => pair (fun post body => .header l (lower c g) post body) (emit c j) (emit c b)
  | .deferAt p d b => pair (.protect p) (emit c b) (emit c d)
  | .borrow p x k w b => (emit c b).map (.pin p x k w)
  | .require p g b => if p.ok && gate c g then emit c b else none
  | .whenEq x n a b => if x == n then emit c a else emit c b
  | .orPanic p g b => (emit c b).map (.test (lower c g) · (.abortAt p))
  | .fallback g a b => pair (.test (lower c g)) (emit c a) (emit c b)
  | .compute r x => (stage r x).map .snapshot
  | .scalarResult p r h =>
    match ThorSemantics.selectPhase r,produce c h with
    | .reject,_ => none
    | _,.data [n] => some (.snapshot (.word n))
    | .runtime,.trap => some (.abortAt p)
    | _,_ => none
  | .withOwner p x h b => allocate p x (produce c h) (emit c b)
  | .invoke p r ds arg dst b => (dispatch c r ds).bind fun d =>
      (emit c b).map (.invoke p d.key [lower c arg] [d.param] (Flow.compile (lower c) d.body) dst)

theorem bridge (c : Config) (e : Surface) :
    emit c e = (expand c e).map (Flow.compile (lower c)) := by
  induction e with
  | core | tail => rfl
  | sequence a b ha hb | branch _ a b ha hb | fallback _ a b ha hb
  | loop _ _ a b ha hb | deferAt _ a b ha hb =>
    simp only [emit,expand,ha,hb]
    cases expand c a <;> cases expand c b <;> rfl
  | borrow _ _ _ _ b ih | orPanic _ _ b ih =>
    simp only [emit,expand,ih]
    cases expand c b <;> rfl
  | require p g _ ih =>
    simp only [emit,expand,ih]
    cases (p.ok && gate c g) <;> rfl
  | whenEq x n _ _ ha hb => by_cases h : x = n <;> simp [emit,expand,h,ha,hb]
  | compute r x =>
    simp only [emit,expand,staged c]
    cases phase r x <;> rfl
  | scalarResult p r h =>
    simp only [emit,expand,helper,policyExact]
    cases byDemand r <;> first | rfl | split <;> rfl
  | withOwner _ _ h b ih =>
    simp only [emit,expand,helper,ih]
    cases expect c h <;> cases expand c b <;> rfl
  | invoke _ r ds _ _ b ih =>
    simp only [emit,expand,selected,ih]
    cases resolve c r ds <;> cases expand c b <;> rfl

theorem noRetry (c : Config) (p : Site) (r : ThorSemantics.Request) (h : Helper)
    (started : byDemand r = .execute) (failed : expect c h = .trap) :
    emit c (.scalarResult p r h) = none := by
  simp [emit,policyExact,started,helper,failed]

theorem erased (c : Config) (p : Site) (g : Gate) (b : Surface) (t : Flow.Instr) :
    emit c (.require p g b) = some t ↔ p.ok ∧ Allows c g ∧ emit c b = some t := by
  simp [emit,← decision,and_assoc]

-- Any supported composition, at any stack depth. Matching includes
-- continuations, pending handlers, heap, effects and allocation choices.
theorem joins (c : Config) (e : Surface) (b : Flow.Stmt) (t : Flow.Instr)
    (hs : expand c e = some b) (ht : emit c e = some t)
    (context : Flow.Stmt → Flow.Cursor Flow.Stmt) (p : Storage.Policy) (n : Nat) :
    t = Flow.compile (lower c) b ∧
    Flow.advance (Flow.targetStep c p) ((context b).map (Flow.compile (lower c))) n =
      (Flow.advance (Flow.source c p) (context b) n).map (Flow.compile (lower c)) := by
  rw [bridge,hs] at ht
  exact ⟨(Option.some.inj ht).symm,Flow.everyJoin (Contexts.canonical c) p _ n⟩

inductive Region where
  | native (b : Flow.Instr)
  | thor (e : Surface)

abbrev UnitCode := Flow.Program Region

def accepted (c : Config) (u : UnitCode) : Bool :=
  match u.code with
  | .native b => Flow.admissible c ⟨u.api,b⟩
  | .thor e => (expand c e).any fun b => Flow.valid c ⟨u.api,b⟩

def meaning : ThorBoundary.Meaning UnitCode Config Flow.Call Interface Flow.Path where
  valid c u := accepted c u = true
  api _ u := u.api
  permits c u i := accepts c u.api i.input = true
  observes c u i o := match u.code with
    | .native b => Flow.odin.observes c ⟨u.api,b⟩ i o
    | .thor e => ∃ b, expand c e = some b ∧ Flow.thor.observes c ⟨u.api,b⟩ i o

def build (c : Config) (u : UnitCode) : Option (Flow.Program Flow.Instr) := do
  let b ← match u.code with
    | .native b => some b
    | .thor e => emit c e
  let t := Flow.Program.mk u.api b
  guard (Flow.admissible c t)
  return t

theorem admitted (c : Config) (a : Interface) (b : Flow.Stmt) :
    Flow.admissible c ⟨a,Flow.compile (lower c) b⟩ = Flow.valid c ⟨a,b⟩ := by
  simp only [Flow.admissible,Flow.valid,Flow.checked (Contexts.canonical c),Flow.coverage]

-- No obligation to provide a translation certificate or assume that
-- a target is available. Invalid input cannot produce a valid-looking unit.
theorem coverage (c : Config) (u : UnitCode) :
    (build c u).isSome = accepted c u := by
  obtain ⟨a,b|e⟩ := u
  · cases h : Flow.admissible c ⟨a,b⟩ <;> simp [accepted,build,guard,h]
  · simp only [accepted,build,bridge]
    cases expand c e with
    | none => rfl
    | some b => cases h : Flow.valid c ⟨a,b⟩ <;> simp [guard,admitted,h]

theorem correct : ThorBoundary.Correct meaning Flow.odin build := by
  intro c u ok
  change accepted c u = true at ok
  obtain ⟨a,b|e⟩ := u
  · change Flow.admissible c ⟨a,b⟩ = true at ok
    exact ⟨⟨a,b⟩,by simp [build,guard,ok],ok,rfl,fun _ h => h,
      fun _ _ => ⟨_,rfl⟩,fun _ _ _ h => h⟩
  · simp only [accepted] at ok
    cases h : expand c e with
    | none => rw [h] at ok; contradiction
    | some b =>
      rw [h] at ok
      change Flow.valid c ⟨a,b⟩ = true at ok
      refine ⟨⟨a,Flow.compile (lower c) b⟩,by simp [build,bridge,h,guard,admitted,ok],
        (admitted c a b).trans ok,rfl,fun _ k => k,fun _ _ => ⟨_,rfl⟩,?_⟩
      intro i _ o obs
      exact ⟨b,h,(Flow.allPaths (Contexts.canonical c) i.policy (Flow.start b i.input)).symm.trans obs⟩

-- Static checks run on *both* runtime arms even for a literal guard.
-- Only a build-time conditional can remove a branch from this judgment.
def active : Surface → List (Site × Gate)
  | .core _ | .tail _ | .compute .. | .scalarResult .. => []
  | .require p g b => (p,g) :: active b
  | .sequence a b | .branch _ a b | .fallback _ a b
  | .loop _ _ a b | .deferAt _ a b => active a ++ active b
  | .whenEq x y a b => if x = y then active a else active b
  | .borrow _ _ _ _ b | .orPanic _ _ b | .withOwner _ _ _ b
  | .invoke _ _ _ _ _ b => active b

theorem checked (c : Config) (e : Surface) :
    (expand c e).isSome → (active e).all (fun pg => gate c pg.2) := by
  induction e with
  | core | tail | compute | scalarResult => simp [active]
  | sequence a b ha hb | branch _ a b ha hb | fallback _ a b ha hb
  | loop _ _ a b ha hb | deferAt _ a b ha hb =>
    simp only [expand,active,List.all_append]
    cases sa : expand c a <;> cases sb : expand c b <;> simp_all [pair] <;> exact ⟨ha,hb⟩
  | borrow _ _ _ _ b ih | orPanic _ _ b ih => simpa [active,expand] using ih
  | require p g b ih =>
    unfold expand active
    split
    · simp_all
      exact ih
    · simp
  | whenEq x y a b ha hb =>
    by_cases h : x = y
    · simpa only [active,expand,ite_eq_left h] using ha
    · simpa only [active,expand,ite_eq_right h] using hb
  | withOwner _ _ h b ih =>
    simp only [active,expand]
    cases expect c h <;> simp [owner,-List.all_eq_true] <;> exact ih
  | invoke _ r ds _ _ b ih =>
    simp only [active,expand]
    cases resolve c r ds <;> simp [-List.all_eq_true] <;> exact ih

inductive Kind where
  | ownership | purity | immutable | unused | allocation | index | constraint
  deriving DecidableEq, Repr

def kind : Gate → Kind
  | .contract _ => .ownership
  | .checkedFn _ => .purity
  | .immutable .. => .immutable
  | .unused .. => .unused
  | .noAlloc .. => .allocation
  | .loopIndex .. => .index
  | .oneOf .. => .constraint

def fault (c : Config) (e : Surface) (d : Site × Kind) :=
  ∃ pg ∈ active e, ¬ Allows c pg.2 ∧ (pg.1,kind pg.2) = d

def diagnose (c : Config) (e : Surface) :=
  ((active e).filter (fun pg => !gate c pg.2)).map fun pg => (pg.1,kind pg.2)

theorem exactDiagnostics (c : Config) (e : Surface) (d : Site × Kind) :
    d ∈ diagnose c e ↔ fault c e d := by
  simp [diagnose,fault,List.mem_map,← decision,and_assoc]

theorem rejected (a : Interface) :
    ThorBoundary.Rejects (fun c e => ∃ d, fault c e d) fault
      (fun c e => (build c ⟨a,.thor e⟩,diagnose c e)) := by
  rintro c e ⟨d,w⟩
  refine ⟨?_,d,(exactDiagnostics c e d).mpr w,w⟩
  change build c ⟨a,.thor e⟩ = none
  rcases w with ⟨pg,m,h,_⟩
  cases built : build c ⟨a,.thor e⟩ with
  | none => rfl
  | some t =>
    have ok := coverage c ⟨a,.thor e⟩
    rw [built] at ok
    simp only [Option.isSome_some,accepted] at ok
    cases he : expand c e with
    | none => rw [he] at ok; contradiction
    | some b =>
      have all := checked c e (by simp [he])
      exact (h ((decision c _).mp (List.all_eq_true.mp all pg m))).elim

end ThorExtension
