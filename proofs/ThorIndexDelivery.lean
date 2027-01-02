import ThorIndexRoute
import ThorIndexOdin

/- Connect the production observation to the input and output grammars.
   The constructive result needs only input facts. The second judgment is
   about arbitrary delivered bytes, including files from an old build. -/
namespace ThorIndexDelivery
set_option maxRecDepth 32000
open ThorInput ThorIndexSource ThorIndexRoute ThorIndexOdin ThorIndex
open ThorIndexBytes (Example raw term returned)
open ThorEvaluation (Calls)

def destination (src : Bytes) (p : Packet) (salt path : String) :=
  (extract src p).bind (fun s => lower src s salt path)

-- Every premise here can be decided without generating the target.
structure SourceFacts (src : Bytes) (p : Packet) (s : Site) (t : Term) : Prop where
  parsed : project src = some s
  actual : extract src p = some s
  result : returned src = some t
  declared : slots src s = some t

def TypedResult (src : Bytes) (t : Term) :=
  ∃ ps p ev, derive false src = some ps ∧ p ∈ ps ∧ ev ∈ p.events ∧
    ev.op = .result t ∧ Integer ev.locals ev.calls t

theorem typed {src t} (result : returned src = some t) : TypedResult src t := by
  simp only [returned,bind,Option.bind_eq_some_iff] at result
  obtain ⟨ps,hp,p,head,ev,tail,result⟩ := result
  split at result
  · rename_i u op
    cases result
    have mem := List.mem_of_mem_head? (a := p) (l := ps) head
    have present := List.mem_of_mem_getLast? (a := ev) (l := p.events) tail
    exact ⟨ps,p,ev,hp,mem,present,op,operands_typed hp mem present t (by simp [op,operands])⟩
  · contradiction

theorem examples (e : Example) :
    SourceFacts (raw e) (packet e) (expected e) (term e) := by
  refine ⟨projected e, by rw [agree,projected], ThorIndexBytes.resolved e, ?_⟩
  rw [← inverse _ _ "" ""]
  exact reread ..

theorem construct {src p s t} (h : SourceFacts src p s t) (salt path : String) :
    ∃ out, compileFile src salt path = some out ∧ destination src p salt path = some out ∧
      readFile src s salt path out = some t := by
  refine ⟨layout src s salt path,?_,?_,?_⟩
  · rw [compileFile,h.parsed]
    exact lower_total ..
  · rw [destination,h.actual]
    exact lower_total ..
  · rw [inverse,h.declared]

-- Raw file bytes are compared in full. Each current command observes a
-- complete list of active source files and the signed runtime declaration.
-- A hit has no authority to choose its own source, mode or target path.
structure Delivery where
  files : List (Bytes × Bytes)
  runtimeDecl : String
  checked : Bool
  deriving DecidableEq

def packageFile (file out : Bytes) : Delivery :=
  ⟨[(file,out)],ThorIndexBridge.guardText ThorIndexBridge.standard,true⟩

def agrees (src : Bytes) (p : Packet) (s : Site) (t : Term) :=
  project src == some s && extract src p == some s &&
  returned src == some t && slots src s == some t

def validate (src : Bytes) (p : Packet) (s : Site) (t : Term)
    (salt path : String) (file : Bytes) (d : Delivery) : Bool :=
  agrees src p s t && decide (d = packageFile file (layout src s salt path))

theorem input_iff (src p s t) :
    agrees src p s t = true ↔ SourceFacts src p s t := by
  simp only [agrees,Bool.and_eq_true,beq_iff_eq]
  exact ⟨fun h => ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩,
    fun h => ⟨⟨⟨h.parsed,h.actual⟩,h.result⟩,h.declared⟩⟩

theorem unique {src p s t salt path file d} :
    validate src p s t salt path file d = true ↔
      SourceFacts src p s t ∧ d = packageFile file (layout src s salt path) := by
  rw [validate,Bool.and_eq_true,input_iff,decide_eq_true_eq]

theorem changed {src p s t salt path file d d'}
    (ok : validate src p s t salt path file d = true) (diff : d ≠ d') :
    validate src p s t salt path file d' = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact diff ((unique.mp ok).2.trans (unique.mp h).2.symm)

-- Output interpretation only runs after recovering the slots from the
-- target. No assumption about hit/miss, a content hash or a trusted trace.
theorem observed {src p s t salt path file d}
    (ok : validate src p s t salt path file d = true)
    (f : Calls) (k : Int → Work α) :
    ∃ out u, d.files = [(file,out)] ∧ d.checked = true ∧
      d.runtimeDecl = ThorIndexBridge.shippedGuard ∧
      destination src p salt path = some out ∧
      returned src = some t ∧ TypedResult src t ∧ readFile src s salt path out = some u ∧
      after (execute f u) k = after (lift (ThorEvaluation.evaluate .checked f t)) k := by
  obtain ⟨h,rfl⟩ := unique.mp ok
  refine ⟨layout src s salt path,t,rfl,rfl,ThorIndexBridge.runtime_source.symm,?_,h.result,typed h.result,?_,?_⟩
  · rw [destination,h.actual]
    exact lower_total ..
  · rw [inverse,h.declared]
  · rw [semantics]

-- Decide the wider pilot domain from the source alone. This check
-- performs no rendering and reads neither Odin files nor certificates.
def supported (src : Bytes) : Bool :=
  match project src,fromSource src,returned src with
  | some s,some p,some t => agrees src p s t
  | _,_,_ => false

theorem domain {src} : supported src = true ↔ ∃ p s t, SourceFacts src p s t := by
  constructor
  · unfold supported
    split
    · intro h
      exact ⟨_,_,_,(input_iff ..).mp h⟩
    · intro h
      contradiction
  · rintro ⟨p,s,t,h⟩
    rw [supported,h.parsed,(anchored h.actual).1,h.result]
    exact (input_iff ..).mpr h

-- All supported sources, including unfamiliar names and layouts, have
-- a unique packet and delivery under the decoded plan. The independent
-- edit-list replay is a further check performed by accepts below.
theorem preserves {src} (h : supported src = true) (salt path : String) (file : Bytes)
    (f : Calls) (k : Int → Work α) :
    ∃ p s t out, fromSource src = some p ∧ project src = some s ∧
      returned src = some t ∧ TypedResult src t ∧ compileFile src salt path = some out ∧
      destination src p salt path = some out ∧ readFile src s salt path out = some t ∧
      after (execute f t) k = after (lift (ThorEvaluation.evaluate .checked f t)) k ∧
      ∀ q d, validate src q s t salt path file d = true ↔ q = p ∧ d = packageFile file out := by
  obtain ⟨p,s,t,facts⟩ := domain.mp h
  have origin := (anchored facts.actual).1
  refine ⟨p,s,t,layout src s salt path,origin,facts.parsed,facts.result,typed facts.result,?_,?_,?_,?_,?_⟩
  · rw [compileFile,facts.parsed]
    exact lower_total ..
  · rw [destination,facts.actual]
    exact lower_total ..
  · rw [inverse,facts.declared]
  · rw [semantics]
  · intro q d
    rw [unique]
    constructor
    · rintro ⟨other,eq⟩
      exact ⟨Option.some.inj ((anchored other.actual).1.symm.trans origin),eq⟩
    · rintro ⟨rfl,eq⟩
      exact ⟨facts,eq⟩

-- Closed pilot. There is no resulting-file, parse-success, execution,
-- or cache-invariant hypothesis. The salt and path remain symbolic.
theorem pilot (e : Example) (salt path : String) (file : Bytes)
    (f : Calls) (k : Int → Work α) :
    excerpt 209 559 = modeSource ∧ excerpt 21600 1058 = dispatchSource decision ∧
    ThorIndexPlan.handwritten = ThorIndexPlan.printKernel ThorIndexPlan.kernel ∧
    ThorIndexDecode.decode ThorIndexPlan.production = some ThorIndexPlan.schedule ∧
    runtimeLines sequenceModule = interfaceLines ∧
    ThorIndexBridge.shippedGuard = ThorIndexBridge.guardText ThorIndexBridge.standard ∧
    ∃ out, out = ThorIndexBytes.output e salt path ∧
      compileFile (raw e) salt path = some out ∧
      destination (raw e) (packet e) salt path = some out ∧
      validate (raw e) (packet e) (expected e) (term e) salt path file (packageFile file out) = true ∧
      returned (raw e) = some (term e) ∧ TypedResult (raw e) (term e) ∧
      readFile (raw e) (expected e) salt path out = some (term e) ∧
      after (execute f (term e)) k =
        after (lift (ThorEvaluation.evaluate .checked f (term e))) k := by
  refine ⟨installed.1,installed.2,ThorIndexPlan.shipped.2,ThorIndexDecode.installed,
    linked.1,linked.2,
    layout (raw e) (expected e) salt path,same_image ..,total ..,?_,unique.mpr ⟨examples e,rfl⟩,
    (examples e).result,typed (examples e).result,reread ..,?_⟩
  · rw [destination,agree,projected]
    exact lower_total ..
  · rw [semantics]

-- The observation test gets no Example, expected site or expected result.
-- Use the independent edit-list reader as a second check on real files.
def accepts (src : Bytes) (p : Packet) (salt path : String) (file : Bytes)
    (d : Delivery) : Bool :=
  match project src,returned src,d.files with
  | some s,some t,[(_,out)] =>
    validate src p s t salt path file d && generated src out (word path) (word salt)
  | _,_,_ => false

theorem accepted {src p salt path file d}
    (h : accepts src p salt path file d = true) :
    ∃ s t out, validate src p s t salt path file d = true ∧ d.files = [(file,out)] ∧
      ThorIndexBridge.fresh ⟨src,path,salt,[]⟩ = some out := by
  unfold accepts at h
  split at h
  · rename_i s t name out hs ht hd
    rw [Bool.and_eq_true] at h
    obtain ⟨ok,other⟩ := h
    obtain ⟨ps,deriv,eq⟩ := reconstructed other
    have same := congrArg Delivery.files (unique.mp ok).2
    rw [hd] at same
    simp only [packageFile,List.cons.injEq,Prod.mk.injEq] at same
    refine ⟨s,t,out,ok,?_,?_⟩
    · rw [hd,same.1.1]
    · simp only [ThorIndexBridge.fresh,deriv,Option.bind,eq]
  · contradiction

-- Completeness and uniqueness for each closed input. A source path and
-- private salt in the reader's domain suffice. No successful replay,
-- certificate, cache entry or premise about the emitted bytes is needed.
theorem all_paths (e : Example) (salt path : String) (file : Bytes) (d : Delivery)
    (ok : ImageInputs (word salt) (word path)) :
    accepts (raw e) (packet e) salt path file d = true ↔
      d = packageFile file (layout (raw e) (expected e) salt path) := by
  constructor
  · intro h
    obtain ⟨s,t,_,v,_⟩ := accepted h
    obtain ⟨facts,r⟩ := unique.mp v
    have site := Option.some.inj (facts.parsed.symm.trans (projected e))
    subst s
    exact r
  · rintro rfl
    rw [accepts,projected,ThorIndexBytes.resolved]
    simp only [packageFile,Bool.and_eq_true]
    refine ⟨unique.mpr ⟨examples e,rfl⟩,?_⟩
    have recon := independent e salt path ok
    unfold ThorIndexBytes.imageAt at recon
    unfold generated
    cases hp : derive false (raw e) <;> simp only [hp,Option.bind] at recon
    · contradiction
    · exact decide_eq_true recon

-- The closed sources determine both halves of the observation. Even a
-- packet with the correct names cannot relocate a use to a declaration.
theorem exact_pair (e : Example) (salt path : String) (file : Bytes) (p : Packet) (d : Delivery)
    (ok : ImageInputs (word salt) (word path)) :
    accepts (raw e) p salt path file d = true ↔
      p = packet e ∧ d = packageFile file (layout (raw e) (expected e) salt path) := by
  constructor
  · intro h
    obtain ⟨_,_,_,v,_⟩ := accepted h
    have a := (anchored (unique.mp v).1.actual).1
    have same := Option.some.inj (a.symm.trans (projected_packet e))
    subst p
    exact ⟨rfl,(all_paths e salt path file d ok).mp h⟩
  · rintro ⟨rfl,target⟩
    exact (all_paths e salt path file d ok).mpr target

-- The same observed package agrees with every history in the cache model.
-- This does not assume that the physical store implements that model.
theorem handoff {src p salt path file d} (h : accepts src p salt path file d = true)
    (env : Bytes) (history : List (ThorIndexBridge.Key × Bool)) (f : Calls) (k : Int → Work α) :
    let cache := history.foldr (fun pair c => ThorIndexBridge.publish c pair.1 pair.2) []
    supported src = true ∧ ∃ s t out u, project src = some s ∧
      fromSource src = some p ∧ extract src p = some s ∧
      d.files = [(file,out)] ∧ d.checked = true ∧
      d.runtimeDecl = ThorIndexBridge.shippedGuard ∧
      ThorIndexBridge.lookup cache ⟨src,path,salt,env⟩ = some out ∧
      compileFile src salt path = some out ∧ destination src p salt path = some out ∧
      returned src = some t ∧ TypedResult src t ∧ readFile src s salt path out = some u ∧
      after (execute f u) k = after (lift (ThorEvaluation.evaluate .checked f t)) k := by
  dsimp only
  obtain ⟨s,t,data,ok,files,image⟩ := accepted h
  obtain ⟨out,u,eq,checked,rt,produced,result,kind,parsed,sem⟩ := observed ok f k
  have facts := (unique.mp ok).1
  have bytes : data = out := by simpa using files.symm.trans eq
  subst data
  refine ⟨domain.mpr ⟨p,s,t,facts⟩,s,t,out,u,facts.parsed,(anchored facts.actual).1,facts.actual,eq,checked,rt,
    ?_,?_,produced,result,kind,parsed,sem⟩
  · rw [ThorIndexBridge.warm _ _ (ThorIndexBridge.publication history)]
    exact image
  · rw [compileFile,facts.parsed,← facts.actual]
    exact produced

end ThorIndexDelivery
