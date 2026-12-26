import P3Reference
import P3Requests

namespace Production.Standard.Reference.Tests
open PartC ThorScalar
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

def sample : File :=
  ⟨ascii "main",ascii "sample",ascii "x",
    [⟨ascii "a",ascii "2",42⟩,⟨ascii "b",ascii "1",45⟩,⟨ascii "c",ascii "7",43⟩]⟩

def source := include_str "fixtures/arithmetic.thor"

theorem raw : parse (ThorFrontResolve.spelling source) = some sample :=
  parseIff.mpr (by decide +kernel)

-- Truncation, an edited operand, an unsupported operator, and a
-- duplicate declaration must all fall through to the other rules.
example : parse ([368] ++ (bytes sample).drop 1) = none := by decide +kernel
example : parse ((bytes sample).dropLast) = none := by decide +kernel
example : parse ((bytes sample).set 71 120) = none := by decide +kernel
example : parse ((bytes sample).set 69 47) = none := by decide +kernel
example : parse ((bytes sample).set 77 98) = none := by decide +kernel
example : expression sample 5 = -2 := by decide +kernel
example : expression sample 0x8000000000000000 = 8 := by decide +kernel
example : expression sample 5 ≠ 16 := by decide +kernel
example : (scalar sample).must (.invoke "sample" [Pilot.encode 5] Literal.initial)
    (.finite [] (.returned [Pilot.encode (-2)]) Literal.initial) := by
  change expected _ _ = some _
  rfl

-- Real directory selection and default command parsing on a closed
-- store. A per-entry predicate requiring a successful compile would
-- leave this non-vacuity test unusable.
def disk (raw : ThorInput.Bytes) : ThorShipReads.World
  | .binding "/p/." => some (.resolved "/p")
  | .binding "/p" => some (.resolved "/p")
  | .listing dir => if dir = "/p" then some (.members ["main.thor"]) else some .missing
  | .file dir file =>
    if dir = "/p" ∧ file = "main.thor" then some (.data raw) else some .missing
  | _ => none

def request (raw : ThorInput.Bytes) (cmd : String) : Input := ⟨"/p",[cmd],[],[],disk raw⟩

theorem store {raw} (ok : Scope.bytes raw) (cmd : String) : Scope.Store (request raw cmd) := by
  refine ⟨by simp [Scope.bytes,request],by simp [request],⟨["/p"],?_⟩,
    ⟨[("/p","main.thor")],?_⟩,?_⟩
  · intro dir names h
    by_cases eq : dir = "/p" <;> simp_all [Physical.effective,request,disk]
  · intro dir name data h
    simp [Physical.effective,request,disk,Physical.overrideAt] at h
    split at h <;> simp_all
  · intro dir names h
    by_cases eq : dir = "/p" <;> simp_all [Physical.effective,request,Physical.overrideAt,disk]
    rw [← h]
    change ∀ name ∈ ["main.thor"], _
    intro name mem
    cases List.mem_singleton.mp mem
    exact ⟨_,rfl⟩

deriving instance DecidableEq for Origins.Prepared

def selected (raw : ThorInput.Bytes) (a : ThorShipPlan.Action) : Origins.Prepared :=
  ⟨"/p",[],[],⟨a,".",[],[],[]⟩,.package "/p" .entry,[⟨"/p","main.thor",raw⟩]⟩

theorem byteValues (xs : List UInt8) : Scope.bytes (xs.map UInt8.toNat) := by
  intro b mem
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp mem
  exact x.toNat_lt

theorem ordinary (a : ThorShipPlan.Action) (mem : a ∈ [.build,.run,.vet]) :
    Applies (fun _ _ => True) RequestTests.host (request (bytes sample) (ThorShipPlan.name a)) (selected (bytes sample) a) sample := by
  refine ⟨⟨?_,store (byteValues _) _,by simp [selected],trivial⟩,?_⟩
  all_goals
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl <;> decide +kernel

theorem noOverride (rest : Book) (a : ThorShipPlan.Action) (h : a ∈ [.build,.run,.vet]) :
    extend (fun _ _ => True) rest RequestTests.host (request (bytes sample) (ThorShipPlan.name a)) =
      some ((selected (bytes sample) a).settings RequestTests.host,.valid (scalar sample)) :=
  fixed (ordinary a h) rest

end Production.Standard.Reference.Tests
