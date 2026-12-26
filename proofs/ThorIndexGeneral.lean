import ThorIndexReplay
import ThorIndexExpressions

/- Parameterized source and code generation. Admission is checked entirely
   on the input side. No emitted text or execution result is an input. -/
namespace ThorIndexGeneral
open ThorInput ThorIndexSource ThorIndexResolve ThorIndexState ThorIndexBridge
open ThorIndexProduction ThorIndexDelivery ThorIndexOdin ThorIndex
open ThorIndexBytes (Example raw returned)
open ThorIndexPlan (odin)
open ThorEvaluation (Calls)

/-- Independent lexical environment, flattening inner scopes first. -/
def env (t : Table) (scopes : List Nat) : Bindings :=
  scopes.flatMap fun scope =>
    (t.filter (fun b => b.1.scope == scope)).map fun (s,k) => (s.name,k,s.ty)

theorem scope (t : Table) (x : Bytes) (s : Nat) (tail : Bindings) :
    ((env t [s]) ++ tail).lookup x =
    match lookup t (s,x) with
    | some (sym,k) => some (k,sym.ty)
    | none => tail.lookup x := by
  induction t with
  | nil => simp [env,ThorIndexResolve.lookup]
  | cons a t ih =>
    rcases a with ⟨sym,k⟩
    simp only [env, List.flatMap_cons,List.flatMap_nil,List.append_nil, ThorIndexResolve.lookup] at *
    cases owner : sym.scope == s <;> cases name : sym.name == x <;>
      simp [List.lookup, List.find?, owner, show (x == sym.name) = _ from (BEq.comm ..).trans name, name, ih]

theorem resolution (t : Table) (x : Bytes) (scopes : List Nat) :
    (env t scopes).lookup x = (search t x scopes).map (fun (s,k) => (k,s.ty)) := by
  induction scopes with
  | nil => rfl
  | cons s tail ih =>
    rw [show env t (s::tail) = env t [s] ++ env t tail by simp [env],scope,ih,search]
    cases lookup t (s,x) <;> rfl

inductive Captured : Plan → Prop where
  | literal (s : Site) (b i ds) (h : s.index = .negative ds) :
      Captured ⟨s,b,[(i,s.base)]⟩
  | named (s : Site) (b i j x k) (h : s.index = .variable x k) (ne : i ≠ j) :
      Captured ⟨s,b,[(i,s.base),(j,x)]⟩

def aligned (r : Resolution) : Bool :=
  r.base.name == r.site.base &&
  match r.site.index, r.key with
  | .negative _, none => true
  | .variable x _, some k => k.name == x && r.base.ident != k.ident
  | _, _ => false

theorem captures {r : Resolution} (ok : aligned r = true) : Captured (plan r) := by
  simp only [aligned, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨n,h⟩ := ok
  cases x : r.site.index <;> cases y : r.key <;> simp [x,y] at h
  · simp [plan,ThorIndexState.unique,y,n]
    exact .literal _ _ _ _ x
  · obtain ⟨e,d⟩ := h
    simp [plan,ThorIndexState.unique,y,n,e,List.lookup,beq_eq_false_iff_ne.mpr (Ne.symm d)]
    exact .named _ _ _ _ _ _ x d

theorem arguments (src : Bytes) {p : Plan} (h : Captured p) (pre path : String) (s : State) :
    args src p pre path (reserve s p pre) = some (argsOf src p.site pre path) := by
  cases h with
  | literal _ _ _ _ eq =>
    simp [args,argsOf,reserve,aliases,eq,List.zipIdx,List.lookup,refName] <;> rfl
  | named _ _ _ _ _ _ eq ne =>
    simp [args,argsOf,reserve,aliases,eq,List.zipIdx,List.lookup,refName,beq_eq_false_iff_ne.mpr (Ne.symm ne)] <;> exact ⟨rfl,rfl⟩

def filled (src : Bytes) (p : Plan) (pre path : String) :=
  complete (reserve empty p pre) p pre (odin (argsOf src p.site pre path))

theorem closed (src : Bytes) {p : Plan} (h : Captured p) (pre path : String) :
    close src p pre path empty = some (filled src p pre path) := by
  simp only [close,empty,List.lookup,ThorIndexDecode.installed]
  rw [arguments _ h]
  simp only [bind,Option.bind,ThorIndexBridge.body]
  rfl

theorem assembled (src : Bytes) {p : Plan} (h : Captured p) (salt path : String) :
    assembleFile src p (prefixOf salt) (filled src p (prefixOf salt) path) =
      some (layout src p.site salt path) := by
  simp only [assembleFile,filled,complete,List.lookup,beq_self_eq_true]
  cases h with
  | literal _ _ _ _ eq => simp [layout,stitch,reserve,empty,ThorIndexState.helper,ThorIndexSource.argument,eq] <;> rfl
  | named _ _ _ _ _ _ eq _ => simp [layout,stitch,reserve,empty,ThorIndexState.helper,ThorIndexSource.argument,eq] <;> rfl


open ThorIndexExternal (projected)
open ThorIndexArena (snapshot)
open ThorIndexPublish (Disk Files Domain History package publish)

/-- Input-only decision. Check the two parser/arena paths before asking
    the symbol resolver for the use. No code generator participates. -/
def admit (src : Bytes) : Bool :=
  match projected src with
  | none => false
  | some w =>
    let ns := snapshot w
    match resolveIndex src ns with
    | none => false
    | some r =>
      supported src && aligned r && decide (ThorIndexSource.project src = some r.site) &&
      decide (ThorIndexArena.read (ThorIndexArena.write w) = some ns) &&
      decide (ThorIndexProtocol.decode (ThorIndexProtocol.make ⟨[],[],src⟩) = some w)

theorem accepted {src : Bytes} (h : admit src = true) (cfg : Options) (store : Store)
    (salt path : String) :
    supported src = true ∧
    ThorIndexState.compile cfg store src salt path = compileFile src salt path := by
  unfold admit at h
  split at h
  · contradiction
  · rename_i w hw
    dsimp only at h
    split at h
    · contradiction
    · rename_i r hr
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨dom,align⟩,site⟩,arena⟩,cold⟩ := h
      have wire : ThorIndexProtocol.parser cfg store src = some w := by
        rw [ThorIndexProtocol.parser,same_stdout]
        exact cold
      have cap := captures align
      refine ⟨dom,?_⟩
      rw [ThorIndexState.compile,unchanged cfg wire arena,compileFile,site]
      simp only [bind,Option.bind,Option.map,hr,closed src cap,assembled src cap]
      exact (lower_total ..).symm

theorem alternate {src : Bytes} (h : admit src = true) (cfg : Options)
    (p : ThorIndexReplay.Source) (salt path : String)
    (good : ThorIndexReplay.Records p.digest p.bucket (ThorIndexReplay.request cfg src) p.cache)
    (cold : ThorIndexReplay.Matches (ThorIndexReplay.request cfg src)
      (p.miss (ThorIndexReplay.request cfg src))) :
    ThorIndexReplay.execute cfg p src salt path = compileFile src salt path := by
  have replayed := ThorIndexReplay.replay cfg.enabled good cold
  rw [← (accepted h cfg cfg.arena salt path).2]
  unfold admit at h
  split at h
  · contradiction
  · rename_i w hw
    dsimp only at h
    split at h
    · contradiction
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      have wire : ThorIndexProtocol.parser cfg cfg.arena src = some w := by
        rw [ThorIndexProtocol.parser,same_stdout]
        exact h.2
      have hit : ThorIndexReplay.parse cfg p src = some w := by
        unfold ThorIndexReplay.Matches at replayed
        rw [ThorIndexReplay.parse,ThorIndexProtocol.decode,replayed]
        exact hw
      rw [ThorIndexReplay.execute,ThorIndexState.compile,unchanged cfg hit h.1.2,
          unchanged cfg wire h.1.2]

theorem delivered {src : Bytes} (h : admit src = true) (cfg : Options) (store : Store)
    (salt path : String) {scope : Domain} {d : Disk} (past : History scope d)
    (file : Bytes) (active : scope file = true) (other : Files)
    (f : Calls) (k : Int → Work α) :
    ∃ disk out s t,
      ThorIndexPublish.build cfg store src salt path scope file other d = some disk ∧
      disk.files file = some out ∧ (∀ p, scope p = true → p ≠ file → disk.files p = none) ∧
      ThorIndexSource.project src = some s ∧ returned src = some t ∧ TypedResult src t ∧
      readFile src s salt path out = some t ∧
      after (ThorIndexOdin.execute f t) k = after (lift (ThorEvaluation.evaluate .checked f t)) k := by
  obtain ⟨dom,emit⟩ := accepted h cfg store salt path
  obtain ⟨_,s,t,out,_,origin,res,typed,source,_,parsed,sem,_⟩ :=
    ThorIndexDelivery.preserves dom salt path file f k
  refine ⟨publish d (package scope file out other),out,s,t,?_,?_,?_,origin,res,typed,parsed,sem⟩
  · rw [ThorIndexPublish.build,emit,source]; rfl
  · rw [(ThorIndexPublish.retry past _).2 _ active]; simp [package]
  · intro p hp diff
    rw [(ThorIndexPublish.retry past _).2 _ hp]; simp [package,hp,diff]

end ThorIndexGeneral
