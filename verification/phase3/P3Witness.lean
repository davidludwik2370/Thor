import P3Standalone
import P3Pilot

/- The two existence proofs cannot be discharged using arbitrary
   classifications, e.g. by limiting the language to one trivial program,
   dropping generation, or classifying every warning as a mandatory error.
   These are minimum requirements, never an enumeration of the domain. -/
namespace Production.Witness
open PartC Scaffold
set_option autoImplicit false

def unused := include_str "fixtures/unused_block.thor"
theorem ordinaryWarning :
    unused = "package main\nmain :: proc() { if true { value := 1 } }\n" := by
  decide +kernel

theorem names : forCheck ["quad.thor"] = ["quad.thor"] ∧
    forCheck ["unused_block.thor"] = ["unused_block.thor"] ∧
    forCheck ["--certificate"] = [] := by decide +kernel

def plain (name text : String) (x : Input) :=
  x.argv = ["transpile",name] ∧ Argv.verb [name] = "check" ∧ forCheck [name] = [name] ∧ x.overlays = [] ∧ x.stdin = [] ∧
  x.source (.file x.cwd name) = some (.data (ThorFrontResolve.spelling text))

theorem raw {name text x} (h : plain name text x) :
    generation x ∧ (paired x).argv = ["check",name] ∧
    Physical.effective x (.file x.cwd name) = some (.data (ThorFrontResolve.spelling text)) ∧
    Physical.effective (paired x) = Physical.effective x := by
  obtain ⟨cmd,verb,kept,empty,_,bytes⟩ := h
  refine ⟨by simp [generation,cmd],by simp [paired,cmd,verb,kept],?_,rfl⟩
  simp [Physical.effective,Physical.overrideAt,empty,bytes]

-- A real disk request, an empty history, ordinary settings and a
-- permitted invocation of main on the same request. Use both command
-- paths and require their source judgments to agree.
def optionFree (p : Parts) (a : Attempt) (x : Input) :=
  ∃ session, Load.readOptions p.driver a.platform x = some session ∧
    (∃ file, x.argv[1]? = some file ∧ session.root = .single x.cwd file) ∧
    session.job.flags = []

def both (p : Parts) (a : Attempt) (x : Input) :=
  a.past = [] ∧
  (published p).admitted a x ∧ (published p).admitted a (paired x) ∧
  optionFree p a x ∧ optionFree p a (paired x)

def Positive (p : Parts) (name text : String) :=
  ∃ a x state, plain name text x ∧ both p a x ∧
    p.contract.raw.valid a.platform x ∧ p.contract.raw.valid a.platform (paired x) ∧
    p.contract.raw.permits a.platform x (.start [] state)

def RequiredInputs (p : Parts) :=
  Positive p "quad.thor" Pilot.source ∧ Positive p "unused_block.thor" unused

def InvalidInput (p : Parts) :=
  ∃ a x, plain "quad.thor" Pilot.forbidden x ∧ both p a x ∧
    p.contract.raw.rejects a.platform x ∧ p.contract.raw.rejects a.platform (paired x)

theorem accepts {p} (cases : RequiredInputs p) :
    ∃ a x i, (published p).admitted a x ∧ (published p).thor.valid a.platform x ∧
      (published p).thor.permits a.platform x i := by
  obtain ⟨a,x,state,_,ok,h,_,permits⟩ := cases.1
  exact ⟨a,x,.start [] state,ok.2.1,h,permits⟩

theorem refuses {p} (cases : InvalidInput p) :
    ∃ a x, (published p).admitted a x ∧ (published p).thor.rejects a.platform x := by
  obtain ⟨a,x,_,ok,_,bad⟩ := cases
  exact ⟨a,paired x,ok.2.2.1,checkedPair x,bad⟩

-- Any admitted history for the same environment must work, even when
-- the empty-history proof used a different scheduler or an empty cache.
def Generated (p : Parts) (name text : String) :=
  ∃ a x, plain name text x ∧ both p a x ∧ p.contract.raw.valid a.platform x ∧
    ∀ b : Attempt, b.platform = a.platform → p.contract.scheduling b →
      ∃ y code, (published p).native b x = .done y ∧ generationOnly y ∧ IsReturn p b x y ∧
        p.contract.target b.platform (imageOf y) = some code ∧
        Preserves p.contract.raw p.contract.odin b.platform x y

theorem applies {p name text} (source : Positive p name text) (goal : Standalone p) :
    Generated p name text := by
  obtain ⟨a,x,_,input,spec,valid,_,_⟩ := source
  refine ⟨a,x,input,spec,valid,fun b same scheduler => ?_⟩
  have allowed : (published p).admitted b x := ⟨same.symm ▸ spec.2.1.1,scheduler⟩
  exact goal b x allowed (raw input).1 (by rw [same]; exact valid)

theorem contradictionOnWarning {p : Parts} (evidence : RequiredInputs p)
    (fails : ∀ a x, plain "unused_block.thor" unused x → both p a x →
      ∃ y, (published p).native a x = .done y ∧
        p.contract.target a.platform (imageOf y) = none) : ¬ Standalone p := by
  obtain ⟨a,x,_,spec,boundary,valid,_,_⟩ := evidence.2
  obtain ⟨_,produced,invalid⟩ := fails a x spec boundary
  exact mismatch boundary.2.1 (raw spec).1 valid produced invalid

-- Independent negative control on the native file reader. This policy
-- can be tested by handing a file directly to Odin without running Thor.
-- Quantify over all other files since -file does not add their declarations
-- to this package. The premise is version-specific, never an axiom.
def NativeRefuses (contract : Interface) (platform : Platform) (flags : List String)
    (source : ThorInput.Bytes) :=
  ∀ tree : Tree, ∀ file, tree.lookup file = some source →
    contract.target platform ⟨tree,["file",file] ++ flags⟩ = none

-- General case. If a file is invalid as native Odin, an accepted
-- standalone single-file translation cannot be a byte-for-byte copy.
theorem needsChange {p : Parts} {a x y r session file text}
    (goal : Standalone p) (ok : (published p).admitted a x)
    (emit : generation x) (valid : p.contract.raw.valid a.platform x)
    (produced : (published p).native a x = .done y)
    (files : Native.ObservedFiles p.machine a x y r) (entry : r.entry = .file file)
    (policy : Settings p)
    (read : Load.readOptions p.driver a.platform x = some session)
    (odin : NativeRefuses p.contract a.platform (requested session) text) :
    y.files.lookup file ≠ some text := by
  intro unchanged
  obtain ⟨s,h,settings,_⟩ := policy a x y r ok emit produced files
  rw [read] at h
  cases h
  rw [entry] at settings
  apply mismatch ok emit valid produced _ goal
  unfold imageOf
  rw [settings]
  exact odin _ _ unchanged

end Production.Witness
