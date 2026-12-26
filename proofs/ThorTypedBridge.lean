import ThorTypedSource
import ThorTypedOdin

namespace ThorTyped

def test (a : Source.Alternative) : Odin.Test := ⟨a.bound,a.transform,a.op,a.arm⟩

def lower (c : Config) : Source.Expr → Odin.Term
  | .integer n => .word n
  | .flag b => .constant b
  | .missing => .omit
  | .use k => .slot k
  | .neg x => .minus (lower c x)
  | .interval closed inv x l r =>
    .between (ThorTranslation.upperOp closed) inv (lower c x) (lower c l) (lower c r)
  | .selection x alts other => .dispatch (lower c x) (alts.map test) other
  | .choose b x y => .branch (lower c b) (lower c x) (lower c y)
  | .call p k x => .apply p k (lower c x)
  | .fixed p addr k n x => .direct p c.checked addr k n (Odin.adjust c.fromEnd n x)
  | .index p addr a x => .subscript p c.checked c.fromEnd addr (lower c a) (lower c x)
  | .slice p a l r =>
    let lo := lower c l
    let hi := lower c r
    let plan := ThorIndexProgram.operands (Odin.present lo) (Odin.present hi)
    .section p c.checked c.fromEnd plan (lower c a) lo hi
  | .set p d x => .move p (lower c d) (lower c x)
  | .check p x => .verify p c.assertions (lower c x)
  | .seq x y => .block (lower c x) (lower c y)
  | .early x => .leave (lower c x)

theorem planned (l r : Odin.Term) :
    Odin.initialized (ThorIndexProgram.operands (Odin.present l) (Odin.present r)) l r = true := by
  unfold Odin.initialized
  cases Odin.present l <;> cases Odin.present r <;> decide

theorem testsTyped (c : Config) (h : Interface) (xs : List Source.Alternative) :
    (xs.map test).all (Odin.testOK c h) = xs.all (Source.legal c h) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons,List.all_cons,ih]
    obtain ⟨_,_,op,_⟩ := a
    cases op <;> rfl

theorem typing (c : Config) (h : Interface) (e : Source.Expr) :
    Odin.infer c h (lower c e) = Source.infer c h e := by
  induction e <;> simp only [lower,Odin.infer,Source.infer,planned,ite_true,testsTyped, *]
  all_goals rfl

theorem ranges (closed inv : Bool) (v l r : Value) :
    Odin.compareRange (ThorTranslation.upperOp closed) inv v l r =
    Source.testRange closed inv v l r := by
  cases v <;> cases l <;> cases r <;> first | rfl | simp only [Odin.compareRange,
    Source.testRange,ThorTranslation.endpoints]

theorem switches (c : Config) (i : Input) (v : Value) (other : Nat)
    (xs : List Source.Alternative) :
    Odin.jumps c i v other (xs.map test) = Source.first c i v other xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons,Odin.jumps,Source.first,test,ih,ThorTranslation.comparison]
    cases a.transform <;> rfl

theorem indexOp (c : Config) (p : Site) (addr : Bool) (v j : Value) :
    Odin.address p c.checked c.fromEnd addr v j = Source.atIndex c p addr v j := by
  cases v <;> cases j <;> try rfl
  cases h : c.fromEnd <;> simp only [Source.atIndex,Odin.address,Odin.adjust,h,
    Bool.false_eq_true,ite_false,ite_true,ThorTranslation.location]

theorem foldOp (c : Config) (p : Site) (addr : Bool) (n : Nat) (x : Int) :
    Odin.directAt p c.checked addr n (Odin.adjust c.fromEnd n x) =
    Source.fixedAccess c p addr n x := by
  funext v
  cases v <;> try rfl
  simp only [Source.fixedAccess,Odin.directAt]
  split
  · subst n
    rw [← indexOp]
    rfl
  · rfl

theorem sectionOp (c : Config) (p : Site) (a l r : Value) :
    Odin.sectionAt p c.checked c.fromEnd a l r = Source.subview c p a l r := by
  have b : Odin.loadBound = Source.endpoint := by
    funext d v
    cases v <;> rfl
  cases a <;> try rfl
  simp only [Odin.sectionAt,Source.subview,b]
  rename_i v
  cases Source.endpoint 0 l <;> cases Source.endpoint v.size r <;> try rfl
  cases h : c.fromEnd <;> simp only [Odin.adjust,Bool.false_eq_true,
    ite_false,ite_true,ThorTranslation.slicing]

theorem ordered (c : Config) (i : Input) (l r : Odin.Term) (k : Value → Value → Action) :
    Odin.registers (Odin.eval c i l) (Odin.eval c i r) k
      (ThorIndexProgram.operands (Odin.present l) (Odin.present r)) .absent .absent =
    bind (Odin.eval c i l) (fun x => bind (Odin.eval c i r) (k x)) := by
  have absent (x : Odin.Term) (h : Odin.present x = false) : x = .omit := by
    cases x <;> simp [Odin.present] at *
  cases hl : Odin.present l <;> cases hr : Odin.present r
  · rw [absent l hl,absent r hr]; rfl
  · rw [absent l hl]; rfl
  · rw [absent r hr]; rfl
  · rfl

-- Equal as actions on every intermediate state. The assertion switch
-- stays independent of bounds and type assertion policy.
theorem execution (c : Config) (i : Input) (e : Source.Expr) :
    Odin.eval c i (lower c e) = Source.eval c i e := by
  have idx (p : Site) (w : Bool) (v : Value) :
      Odin.address p c.checked c.fromEnd w v = Source.atIndex c p w v :=
    funext (indexOp c p w v)
  have sectionEq (p : Site) (v : Value) :
      Odin.sectionAt p c.checked c.fromEnd v = Source.subview c p v :=
    funext fun l => funext (sectionOp c p v l)
  have rangeEq (closed inv : Bool) (v l : Value) :
      Odin.compareRange (ThorTranslation.upperOp closed) inv v l =
      Source.testRange closed inv v l := funext (ranges closed inv v l)
  induction e with
  | slice p a l r ha hl hr =>
    simp only [lower,Odin.eval,Source.eval,ordered,sectionEq]
    rw [ha,hl,hr]
  | _ => simp only [lower,Odin.eval,Source.eval,switches,foldOp, *] <;> rfl

inductive Diagnostic | invalidInterface | invalidExpression | wrongResult
  deriving DecidableEq

def target (c : Config) (s : Source.Program) : Odin.Program := ⟨s.api,lower c s.body⟩

def build (c : Config) (s : Source.Program) : Option Odin.Program × List Diagnostic :=
  if !s.api.ok c then (none,[.invalidInterface])
  else match Source.infer c s.api s.body with
    | none => (none,[.invalidExpression])
    | some t => if t = s.api.result then (some (target c s),[]) else (none,[.wrongResult])

def explains (c : Config) (s : Source.Program) : Diagnostic → Prop
  | .invalidInterface => s.api.ok c = false
  | .invalidExpression => s.api.ok c = true ∧ Source.infer c s.api s.body = none
  | .wrongResult => s.api.ok c = true ∧ ∃ t, Source.infer c s.api s.body = some t ∧ t ≠ s.api.result

theorem rejection :
    ThorBoundary.Rejects (fun c s => Source.valid c s = false) explains build := by
  intro c s h
  cases ha : s.api.ok c with
  | false => exact ⟨by simp [build,ha],.invalidInterface,by simp [build,ha],ha⟩
  | true =>
    cases hi : Source.infer c s.api s.body with
    | none => exact ⟨by simp [build,ha,hi],.invalidExpression,by simp [build,ha,hi],ha,hi⟩
    | some t =>
      have ne : t ≠ s.api.result := by
        intro yes
        simp [Source.valid,ha,hi,yes] at h
      exact ⟨by simp [build,ha,hi,ne],.wrongResult,by simp [build,ha,hi,ne],ha,t,hi,ne⟩

theorem correct : ThorBoundary.Correct Source.meaning Odin.meaning
    (fun c s => (build c s).1) := by
  intro c s ok
  change Source.valid c s = true at ok
  refine ⟨target c s, ?_, ?_, rfl, fun _ h => h, fun _ _ => ⟨_,rfl⟩, ?_⟩
  · simp [Source.valid] at ok
    simp [build,ok.1,ok.2]
  · change Odin.valid c (target c s) = true
    simpa only [Odin.valid,Source.valid,target,typing] using ok
  · intro i _ o ho
    change Odin.run c (target c s) i = o at ho
    change Source.run c s i = o
    simpa only [Odin.run,Source.run,target,execution] using ho

-- No impossible signature can make the preservation theorem vacuous.
-- All views may alias one live backing array in this fragment.
def sample (s : Slot) : Key × Value :=
  (s.key, match s.ty with
    | .view w => .slice ⟨⟨0,false⟩,0,s.extent.getD 0,w⟩
    | .int => .num 0
    | _ => .bit false)

def backing (n : Nat) : ThorSemantics.World :=
  {heap := {live := [true]}, cells := [(0,List.replicate n 0)]}

theorem zeroFits (c : Config) : c.fits 0 = true := by
  have pos : 0 < c.limit := Int.pow_pos (by decide : (0:Int) < 2)
  apply decide_eq_true
  omega

theorem sampleFits (c : Config) (n : Nat) (size : c.fits n = true) (s : Slot)
    (ok : s.ok c = true) (le : s.extent.getD 0 ≤ n) :
    argument c (backing n) s (sample s) = true := by
  rcases s with ⟨k,t,a,e⟩
  cases t <;> simp [Slot.ok,publicValue] at ok
  all_goals simp [argument,sample,Value.ty,zeroFits,backing,VetGenerations.State.alive,
    size,List.all_replicate] <;> cases e <;> simp_all

theorem inhabited (c : Config) (h : Interface) (ok : h.ok c = true) :
    ∃ i, accepts c h i = true := by
  have valid : ∀ p ∈ h.params, p.ok c = true := by
    simp only [Interface.ok,Bool.and_eq_true,List.all_eq_true] at ok
    exact ok.1.1.1
  let sizes := h.params.map fun s => s.extent.getD 0
  have cap : ∃ n : Nat, c.fits n = true ∧ ∀ s ∈ h.params, s.extent.getD 0 ≤ n := by
    cases m : sizes.max? with
    | none =>
      have empty := List.max?_eq_none_iff.mp m
      simp [sizes] at empty
      exact ⟨0,zeroFits c,by simp [empty]⟩
    | some n =>
      obtain ⟨member,greatest⟩ := List.max?_eq_some_iff.mp m
      refine ⟨n,?_,fun s hs => greatest _ (List.mem_map.mpr ⟨s,hs,rfl⟩)⟩
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp member
      have good := valid s hs
      rcases s with ⟨k,t,a,e⟩
      cases e
      · exact zeroFits c
      cases t <;> simp only [Slot.ok,
        Bool.and_eq_true, Bool.false_eq_true, and_false] at good
      all_goals exact good.2
  obtain ⟨n,size,le⟩ := cap
  refine ⟨⟨h.params.map sample,backing n,fun _ x _ => .returns x⟩, ?_⟩
  have pairs (ps : List Slot) (each : ∀ s ∈ ps, argument c (backing n) s (sample s) = true) :
      ((ps.zip (ps.map sample)).all fun (p,v) => argument c (backing n) p v) = true := by
    induction ps with
    | nil => rfl
    | cons s ps ih =>
      rw [List.map_cons,List.zip_cons_cons,List.all_cons]
      exact Bool.and_eq_true_iff.mpr ⟨each s (by simp),ih fun p hp => each p (by simp [hp])⟩
  apply Bool.and_eq_true_iff.mpr
  exact ⟨by simp, pairs h.params fun s hs => sampleFits c n size s (valid s hs) (le s hs)⟩

end ThorTyped
