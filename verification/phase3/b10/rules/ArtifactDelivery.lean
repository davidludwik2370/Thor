import ArtifactExecution

namespace Production.Standard.Final.Binding.ArtifactReview
open Boundary Boundary.Contracts Boundary.Correspondence Provision
set_option autoImplicit false

theorem dynamicProvider (h : Provisioning) (r : Rust.Primitives) (o : Odin.Primitives)
    (m : Deployment.Recipe) (stop : Crate → Bool) (w : World)
    (old : Laws (spec h r o m) w) :
    Laws (spec h (withhold r stop) o m) w := by
  apply transfer _ _ _ _ _ _ old
  · rw [sameSelection]
    exact fun _ _ _ _ hit => hit
  intro k fs args c _ a x t runs
  change RustOps.execution (Rust.language (withhold r stop)) k c fs a x = some t at runs
  cases flag : stop c with
  | true => rw [noExecution _ _ _ _ _ _ _ flag] at runs; cases runs
  | false => rw [sameExecution _ _ _ _ _ _ _ flag] at runs; exact runs

-- Nonemptiness can survive too, if there is a separate live sample.
-- No physical or logical witness is postulated.
theorem dynamicLive (h : Provisioning) (r : Rust.Primitives) (o : Odin.Primitives)
    (m : Deployment.Recipe) (stop : Crate → Bool) (old : Live (spec h r o m))
    (a : PartC.Attempt) (fs args c x t)
    (base : a.platform = h.baseline) (keep : stop c = false)
    (ok : (spec h r o m).resolve (kit a.platform) fs args = some c)
    (ran : (spec h r o m).rust (kit a.platform) c fs a x = some t) :
    Live (spec h (withhold r stop) o m) := by
  obtain ⟨w,laws⟩ := old.consistent
  refine ⟨⟨w,dynamicProvider _ _ _ _ _ _ laws⟩,⟨a,fs,args,c,x,t,base,?_,?_⟩,old.odin⟩
  · rw [sameSelection]; exact ok
  change RustOps.execution (Rust.language (withhold r stop)) _ _ _ _ _ = some t
  rw [sameExecution _ _ _ _ _ _ _ keep]
  exact ran

-- The first dynamic fragment gives a positive answer only for a
-- function returning unit. Preserve its entire contract too.
def unmodeled (c : Crate) := (CargoPilot.judgment c).isNone

theorem pilotFor (r : Rust.Primitives) (stop : Crate → Bool)
    (keep : ∀ c, CargoPilot.judgment c = some .returnsUnit → stop c = false)
    (law : CargoPilot.Rule r) :
    CargoPilot.Rule (withhold r stop) := by
  have same (k : Kit) (c : Crate) :
      RustOps.accepted (Rust.language (withhold r stop)) k c =
      RustOps.accepted (Rust.language r) k c := by
    simp only [RustOps.accepted,Rust.language,Rust.elaborate,withhold]
    cases r.typecheck k (.binary c) <;> rfl
  refine ⟨by rw [samePreparation]; exact law.script,?_,?_⟩
  · intro k c hit
    rw [same]
    refine ⟨(law.unit k c hit).1,?_⟩
    intro fs a x
    have kept := keep c hit
    rw [sameExecution _ _ _ _ _ _ _ kept]
    exact (law.unit k c hit).2 fs a x
  · intro k c hit
    rw [same]
    exact law.invalid k c hit

theorem pilot (r : Rust.Primitives) (law : CargoPilot.Rule r) :
    CargoPilot.Rule (withhold r unmodeled) :=
  pilotFor r unmodeled (fun _ hit => by simp [unmodeled,hit]) law

-- The build clause of OrdinaryDomain guarantees a real request.
theorem request {s : Specification} {w : World} (ordinary : OrdinaryDomain s w) :
    ∃ a x, Request w a x := by
  obtain ⟨a,_,_,fair,actions⟩ := ordinary
  obtain ⟨good,_,_,_,_,_,_,_,_,_,_,_,ok,_⟩ := actions .build (by simp)
  dsimp only at ok
  unfold book at ok
  split at ok
  · rename_i yes
    obtain ⟨_,i,_,_,entry,_⟩ := yes
    exact ⟨a,_,fair,_,i,entry,.inl rfl⟩
  · cases ok

-- No observer can supply execution for an excluded entry. This is
-- exactly the production obligation, including ordinary build requests.
theorem needsExecution (h : Provisioning) (r : Rust.Primitives) (o : Odin.Primitives)
    (stop : Crate → Bool) (m : Deployment.Recipe)
    (ready : ∃ obs, Duties ⟨h,withhold r stop,o⟩ obs) :
    ∃ c, c.root = "rust/src/main.rs" ∧
      (∀ file ∈ encode Revision.sources, External.bytesAt c.files file.1 = some file.2) ∧
      stop c = false := by
  obtain ⟨_,all⟩ := (exactSlots _).mp ready
  obtain ⟨live,ok⟩ := all m
  obtain ⟨w,laws⟩ := live.consistent
  obtain ⟨link,ordinary,_⟩ := ok w laws
  obtain ⟨a,x,job⟩ := request ordinary
  obtain ⟨c,_,resolved,runs⟩ := link.defined a x job
  refine ⟨c,resolved.2.1,resolved.2.2,?_⟩
  cases flag : stop c with
  | false => rfl
  | true =>
    change RustOps.execution (Rust.language (withhold r stop)) _ c _ a x = some _ at runs
    rw [noExecution _ _ _ _ _ _ _ flag] at runs
    cases runs

-- Separate the executable check of this pinned revision from
-- the universally quantified proof. The input premise never looks
-- at the compiler's behavior or any evidence of a successful build.
def outside (files : PartC.Tree) : Bool :=
  match External.bytesAt files "rust/src/main.rs" with
  | some bs => (Independent.Cargo.classify bs).isNone
  | none => false

theorem present (fs : PartC.Tree) (path : String) (bytes : ThorInput.Bytes)
    (ok : External.bytesAt fs path = some bytes) : (path,bytes) ∈ fs := by
  unfold External.bytesAt at ok
  split at ok
  · rename_i name bs he
    have both := List.mem_filter.mp (show (name,bs) ∈ fs.filter (·.1 == path) from by simp [he])
    have eq : name = path := eq_of_beq both.2
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,_,rfl⟩ := ok
    rw [← eq]
    exact both.1
  · cases ok

theorem notReady (h : Provisioning) (r : Rust.Primitives) (o : Odin.Primitives)
    (actual : outside (encode Revision.sources) = true) :
    ¬ ∃ obs, Duties ⟨h,withhold r unmodeled,o⟩ obs := by
  intro ready
  obtain ⟨c,root,all,kept⟩ := needsExecution h r o unmodeled .offline ready
  unfold outside at actual
  split at actual
  · rename_i bytes hit
    have read : Independent.Cargo.read c.files c.root = some bytes := by
      rw [root]
      exact all _ (present _ _ _ hit)
    have none := Option.isNone_iff_eq_none.mp actual
    simp [unmodeled,CargoPilot.judgment,read,none] at kept
  · cases actual

#guard outside (encode Revision.sources)

-- Any conditions on the physical provider and its artifacts may
-- be included in the observations, even the entire provider by equality.
-- A source-to-effect derivation would depend on the language itself and
-- therefore is deliberately outside this class of physical observations.
theorem physicalEvidence (h : Provisioning) (r : Rust.Primitives) (o : Odin.Primitives)
    (actual : outside (encode Revision.sources) = true)
    (observed : Deployment.Recipe → World → Prop)
    (witness : ∀ m, ∃ w, Laws (spec h r o m) w ∧ observed m w) :
    ∃ alt : Rust.Primitives,
      (∀ m, (spec h alt o m).resolve = (spec h r o m).resolve) ∧
      (∀ m, ∃ w, Laws (spec h alt o m) w ∧ observed m w) ∧
      (CargoPilot.Rule r → CargoPilot.Rule alt) ∧
      (∀ catalog, (∃ view, PackageOps.Static.Rule catalog r view) →
        ∃ view, PackageOps.Static.Rule catalog alt view) ∧
      ¬ ∃ obs, Duties ⟨h,alt,o⟩ obs := by
  refine ⟨withhold r unmodeled,fun m => sameSelection h r o m _,?_,pilot r,?_,notReady h r o actual⟩
  · intro m
    obtain ⟨w,laws,seen⟩ := witness m
    exact ⟨w,dynamicProvider _ _ _ _ _ _ laws,seen⟩
  · rintro catalog ⟨view,law⟩
    exact ⟨_,static _ _ _ view law⟩

end Production.Standard.Final.Binding.ArtifactReview
