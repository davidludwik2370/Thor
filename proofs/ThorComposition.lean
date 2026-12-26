import ThorLocalHistory

/- Core 8.2. A family proves single-operand laws. Its code type, emitter,
   interpreter and proof domain can grow independently of declarations.
   The target runs a list of emitted operands without consulting the source. -/
namespace ThorComposition
open ThorLocalTyping ThorLocalEmission ThorLocalSource
open ThorLocalHistory (Inputs History)
open ThorLocalAccess (Flow Admitted)
open ThorFrontInfer (Ty)
open ThorFrontParse (Item)
open ThorFrontGrammar (Stop)
open ThorLocalNative (markers)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

structure Family (W V C : Type) where
  source : Eval W V
  emit : Expr → Option C
  inspect : C → Option (List Ty)
  execute : C → W → Result W V

-- A type-dependent value judgment and a separate condition on abrupt exits.
-- The world carries every observable effect, including allocator captures.
structure Domain (W V : Type) where
  has : V → Ty → Prop
  leaves : Nat → W → Prop
  diverges : W → Prop

variable {W V A C D : Type}

inductive TypedPack (ok : V → Ty → Prop) : List V → List Ty → Prop where
  | nil : TypedPack ok [] []
  | cons : ok v t → TypedPack ok vs ts → TypedPack ok (v::vs) (t::ts)

theorem TypedPack.length_eq {ok : V → Ty → Prop} {vs ts} (p : TypedPack ok vs ts) :
    vs.length = ts.length := by induction p <;> simp_all

def Matches (d : Domain W V) (ts : List Ty) : Result W V → Prop
  | .ok _ vs => TypedPack d.has vs ts
  | .leave k w => d.leaves k w
  | .diverge w => d.diverges w

-- Evidence is relative to the actual old scope. A type-correct result
-- cannot silently change the storage origins consumed by the parent.
structure Contract (d : Domain W V) (i : Inputs) (flag : Bool) (f : Family W V C)
    (e : Expr) (code : C) (fact : Fact) (ts : List Ty) (flows : List Flow) : Prop where
  typed : Typed i.ops i.scope e fact
  shape : results flag fact.meaning = some ts
  access : ThorLocalAccess.sources i.layout i.scope i.store i.other e = some flows
  emitted : f.emit e = some code
  targetType : f.inspect code = some ts
  conforms : ∀ w, Matches d ts (f.source e w)
  agrees : ∀ w, f.execute code w = f.source e w

def Ready (d : Domain W V) (i : Inputs) (flag : Bool) (f : Family W V C) (e : Expr) :=
  ∃ code fact ts flows, Contract d i flag f e code fact ts flows

-- Dispatch is on source syntax alone. Failure of a selected emitter
-- cannot cause a silent retry through the other family.
def union (choose : Expr → Bool) (f : Family W V C) (g : Family W V D) :
    Family W V (Sum C D) where
  source e := if choose e then f.source e else g.source e
  emit e := if choose e then (f.emit e).map Sum.inl else (g.emit e).map Sum.inr
  inspect := Sum.elim f.inspect g.inspect
  execute := Sum.elim f.execute g.execute

theorem dispatch {d i flag choose f g e} :
    Ready (W := W) (V := V) (C := Sum C D) d i flag (union choose f g) e ↔
    if choose e then Ready d i flag f e else Ready d i flag g e := by
  cases choice : choose e <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  · constructor
    · rintro ⟨code,fact,ts,flows,h⟩
      have made := h.emitted
      simp only [union,choice,Bool.false_eq_true,ite_false,Option.map_eq_some_iff] at made
      obtain ⟨x,hx,rfl⟩ := made
      exact ⟨x,fact,ts,flows,h.typed,h.shape,h.access,hx,h.targetType,
        by simpa [union,choice] using h.conforms,by simpa [union,choice] using h.agrees⟩
    · rintro ⟨code,fact,ts,flows,h⟩
      exact ⟨.inr code,fact,ts,flows,h.typed,h.shape,h.access,
        by simp [union,choice,h.emitted],h.targetType,
        by simpa [union,choice] using h.conforms,by simpa [union,choice] using h.agrees⟩
  · constructor
    · rintro ⟨code,fact,ts,flows,h⟩
      have made := h.emitted
      simp only [union,choice,ite_true,Option.map_eq_some_iff] at made
      obtain ⟨x,hx,rfl⟩ := made
      exact ⟨x,fact,ts,flows,h.typed,h.shape,h.access,hx,h.targetType,
        by simpa [union,choice] using h.conforms,by simpa [union,choice] using h.agrees⟩
    · rintro ⟨code,fact,ts,flows,h⟩
      exact ⟨.inl code,fact,ts,flows,h.typed,h.shape,h.access,
        by simp [union,choice,h.emitted],h.targetType,
        by simpa [union,choice] using h.conforms,by simpa [union,choice] using h.agrees⟩

variable {d : Domain W V} {i : Inputs} {flag : Bool} {f : Family W V C}

-- A successful source access check covers every occurrence, even blanks.
theorem availableFlows {p : Parts} {o batch lock}
    (ad : Admitted i.ops i.accepts i.layout i.scope i.store i.other p lock o batch)
    {e} (mem : e ∈ p.initializers) :
    ∃ fs, ThorLocalAccess.sources i.layout i.scope i.store i.other e = some fs := by
  obtain ⟨inputs,ok,_⟩ := ad.origins
  unfold ThorLocalAccess.rhs at ok
  split at ok
  · rename_i h
    simp [List.isEmpty_iff.mp h] at mem
  simp only [bind,Option.bind_eq_some_iff] at ok
  obtain ⟨lists,got,finish⟩ := ok
  clear finish
  generalize p.initializers = es at mem got
  clear ad
  induction es generalizing lists with
  | nil => contradiction
  | cons x xs ih =>
    simp only [List.mapM_cons,bind,Option.bind_eq_some_iff] at got
    obtain ⟨vs,hd,rest,tl,_⟩ := got
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨_,hd⟩
    · exact ih rest later tl

-- Independent code lists, preserving order and repeated occurrences.
inductive Linked (d : Domain W V) (i : Inputs) (flag : Bool) (f : Family W V C) :
    List Expr → List C → Prop where
  | nil : Linked d i flag f [] []
  | cons : Contract d i flag f e code fact ts flows → Linked d i flag f es cs →
      Linked d i flag f (e::es) (code::cs)

theorem available {es} (all : ∀ e ∈ es, Ready d i flag f e) :
    ∃ cs, es.mapM f.emit = some cs ∧ Linked d i flag f es cs := by
  induction es with
  | nil => exact ⟨[],rfl,.nil⟩
  | cons e es ih =>
    obtain ⟨code,_,_,_,head⟩ := all e List.mem_cons_self
    obtain ⟨cs,made,tail⟩ := ih (fun _ h => all _ (List.mem_cons_of_mem _ h))
    exact ⟨code::cs,by simp [List.mapM_cons,head.emitted,made],.cons head tail⟩

theorem length {es cs} (rows : Linked d i flag f es cs) :
    cs.length = es.length := by induction rows <;> simp_all

theorem layout {es cs facts} (rows : Linked d i flag f es cs)
    (types : Many i.ops i.scope es facts) :
    cs.mapM f.inspect = (facts.map Fact.meaning).mapM (results flag) := by
  induction rows generalizing facts with
  | nil => cases types; rfl
  | cons h _ ih =>
    cases types with
    | cons hd tl =>
      have same := ((inferExact _ _ _ _).mpr hd).symm.trans ((inferExact _ _ _ _).mpr h.typed)
      cases Option.some.inj same
      simp only [List.map_cons,List.mapM_cons,h.targetType,h.shape,ih tl]

def stack (f : Family W V C) : List C → W → List V → Result W V
  | [], w, vs => .ok w vs.reverse
  | c::cs, w, vs =>
    match f.execute c w with
    | .ok u xs => stack f cs u (xs.reverse ++ vs)
    | .leave k u => .leave k u
    | .diverge u => .diverge u

theorem executes {es cs} (rows : Linked d i flag f es cs) (w vs) :
    stack f cs w vs = machine f.source es w vs := by
  induction rows generalizing w vs with
  | nil => rfl
  | cons h _ ih =>
    rw [stack,machine,h.agrees]
    split <;> rename_i heq <;> rw [heq] <;> first | exact ih _ _ | rfl

-- Arity in 8.1 quantifies over every expression, even the ones outside
-- this family. Restrict only for this lemma, then remove the restriction
-- from both executions. No unhandled expression can occur in the plan.
theorem scopeArity {es : List Expr} (all : ∀ e ∈ es, Ready d i flag f e) :
    ∃ g : Eval W V, Arity i.ops i.scope flag g ∧ ∀ e ∈ es, ∀ w, g e w = f.source e w := by
  classical
  let g : Eval W V := fun e w => if e ∈ es then f.source e w else .diverge w
  refine ⟨g,?_,fun _ mem _ => ite_eq_left mem⟩
  intro e fact ts w u xs typed shape ok
  unfold g at ok
  split at ok
  · rename_i mem
    obtain ⟨_,_,_,_,h⟩ := all e mem
    have same := ((inferExact _ _ _ _).mpr typed).symm.trans ((inferExact _ _ _ _).mpr h.typed)
    cases Option.some.inj same
    cases Option.some.inj (shape.symm.trans h.shape)
    have values := h.conforms w
    rw [ok] at values
    exact TypedPack.length_eq values
  · contradiction

-- No source-side evaluator is consulted by this interpreter.
def run (rt : Runtime W V A) (out : Output) (o : Observation)
    (f : Family W V C) (cs : List C) (w : W) (pending : Pending A) : Option (Effect W V A) :=
  let captures := out.saves.map fun id => (id,rt.ambient w)
  match stack f cs w [] with
  | .leave k u => some (.leave k u)
  | .diverge z => some (.diverge z)
  | .ok u xs => do
    let rows ← stores rt.values o.slots (inputs o.slots cs.isEmpty xs)
    let ps ← register out.defers (captures.map fun (id,a) => (rt.capturedAt id u).getD a) pending
    return .bind u rows ps

theorem linkedRun {es cs it out o}
    (rows : Linked d i flag f es cs) (eq : (parts it.tree).initializers = es)
    (rt : Runtime W V A) (w pending) :
    run rt out o f cs w pending = odinRun rt out it o f.source w pending := by
  have bare : cs.isEmpty = es.isEmpty := by cases rows <;> rfl
  simp only [run,odinRun,eq,executes rows,bare]
  rfl


def mode (it : Item) (o : Observation) :=
  wantsFlag (parts it.tree).ids (o.valueFacts.map Fact.meaning)

structure Composed (d : Domain W V) (i : Inputs) (f : Family W V C)
    (it : Item) (o : Observation) (out : Output) (cleanup : List Id) (cs : List C) : Prop where
  emitted : (parts it.tree).initializers.mapM f.emit = some cs
  linked : Linked d i (mode it o) f (parts it.tree).initializers cs
  target : cs.mapM f.inspect = (o.valueFacts.map Fact.meaning).mapM (results (mode it o))
  effects : ∀ (A : Type) (rt : Runtime W V A) w pending,
    ∃ effect, sourceRun rt (parts it.tree) o.slots cleanup f.source w pending = some effect ∧
      run rt out o f cs w pending = some effect

theorem compose {raw ts it out dst cleanup o}
    (check : Checks i.ops i.accepts i.scope (parts it.tree) o)
    (pr : Preservation raw ts it out dst cleanup i.ops i.accepts i.scope o)
    (all : ∀ e ∈ (parts it.tree).initializers, Ready d i (mode it o) f e) :
    ∃ cs, Composed d i f it o out cleanup cs := by
  obtain ⟨cs,made,rows⟩ := available all
  refine ⟨cs,made,rows,layout rows check.values,?_⟩
  intro A rt w pending
  obtain ⟨g,arity,eq⟩ := scopeArity all
  have same : evaluate g (parts it.tree).initializers w =
      evaluate f.source (parts it.tree).initializers w :=
    (exactEffects (f := g) (g := g) (es := (parts it.tree).initializers)
      (fun _ _ _ => rfl) w).symm.trans (exactEffects eq w)
  obtain ⟨effect,src,tgt⟩ := pr.execution W V A rt g f.source arity
    (fun e m u => (eq e m u).symm) w pending
  refine ⟨effect,?_,?_⟩
  · simpa only [sourceRun,same] using src
  · rw [linkedRun rows (congrArg Parts.initializers pr.printed.identity)]
    exact tgt

-- Link one target operand per source occurrence. Missing type information
-- on both sides must never be treated as successful agreement.
def schedule (f : Family W V C) (it : Item) (o : Observation) : Option (List C) := do
  let cs ← (parts it.tree).initializers.mapM f.emit
  let actual ← cs.mapM f.inspect
  let expected ← (o.valueFacts.map Fact.meaning).mapM (results (mode it o))
  guard (actual = expected)
  return cs

theorem total {es cs} (rows : Linked d i flag f es cs) :
    ∃ groups, cs.mapM f.inspect = some groups := by
  induction rows with
  | nil => exact ⟨[],rfl⟩
  | cons head _ ih =>
    obtain ⟨groups,rest⟩ := ih
    simp [List.mapM_cons,head.targetType,rest]

theorem scheduled {it o out cleanup cs}
    (ok : Composed d i f it o out cleanup cs) :
    schedule f it o = some cs := by
  obtain ⟨groups,got⟩ := total ok.linked
  simp [schedule,ok.emitted,← ok.target,got,guard]

structure Plan (C : Type) where
  output : Output
  obs : Observation
  batch : ThorLocalAccess.Store
  operands : List C

def build (f : Family W V C) : ThorLocalHistory.Result → Option (Plan C)
  | .active (some p) => do
    return ⟨p.output,p.obs,p.batch,← schedule f p.item p.obs⟩
  | _ => none

theorem delivered {child w k h p it o batch cleanup cs}
    (got : ThorLocalHistory.after child h w k = .active (some p))
    (item : p.item = it) (obs : p.obs = o) (store : p.batch = batch)
    (ok : Composed d i f it o p.output cleanup cs) :
    build f (ThorLocalHistory.after child h w k) = some ⟨p.output,o,batch,cs⟩ := by
  simp [got,build,item,obs,store,scheduled ok]

-- Recheck full access and installation against the parsed Odin declaration.
-- In particular its edit markers need not be the original Thor markers.
-- The caller supplies the *source* permission policy, before erasure.
theorem static {it dst : Item} {out o batch raw ts cleanup}
    (ad : Admitted i.ops i.accepts i.layout i.scope i.store i.other (parts it.tree)
      (ThorLocalAccess.frozen it) o batch)
    (pr : Preservation raw ts it out dst cleanup i.ops i.accepts i.scope o) :
    Admitted i.ops i.accepts i.layout i.scope i.store i.other (parts dst.tree)
      (ThorLocalAccess.frozen it) o batch := by rw [pr.printed.identity]; exact ad

theorem history {child w k start before ts t tail it sep o batch}
    (input : child w k = i) (on : ThorLocalHistory.enabled w i = true)
    (atDecl : k.skip = before.length)
    (src : Source w.source start (before ++ (ts ++ t::tail)))
    (dec : Declaration {} ts it sep) (stop : Stop t)
    (ad : Admitted i.ops i.accepts i.layout i.scope i.store i.other (parts it.tree)
      (ThorLocalAccess.frozen it) o batch) (h : History)
    (all : ∀ e ∈ (parts it.tree).initializers, Ready d i (mode it o) f e) :
    ∃ p dst cs, ThorLocalHistory.after child h w k = .active (some p) ∧
      p.item = it ∧ p.obs = o ∧ p.batch = batch ∧
      Preservation w.source ts it p.output dst ((markers ts).map Prod.fst) i.ops i.accepts i.scope o ∧
      Admitted i.ops i.accepts i.layout i.scope i.store i.other (parts dst.tree)
        (ThorLocalAccess.frozen it) o batch ∧
      Composed d i f it o p.output ((markers ts).map Prod.fst) cs := by
  obtain ⟨p,dst,got,item,obs,b,_,pr⟩ :=
    ThorLocalHistory.preserved input on atDecl src dec stop ad h
  obtain ⟨cs,ok⟩ := compose ad.typed pr all
  exact ⟨p,dst,cs,got,item,obs,b,pr,static ad pr,ok⟩

end ThorComposition
