import ThorScalarNative
import ThorBoundary

/- Source expressions use mathematical residues. Odin uses fixed-width
   operations on values loaded by name from the current lexical environment.
   A final read past the end of the body is never a default zero. -/
namespace ThorScalarExecution
open ThorScalar

def decimal (ds : Bytes) : Nat :=
  ds.foldl (fun v d => 10 * v + (d.toNat - 48)) 0

theorem decimal_bound (ds : Bytes) (valid : ds.all digit) (acc : Nat) :
    ds.foldl (fun v d => 10 * v + (d.toNat - 48)) acc < (acc+1) * 10^ds.length := by
  induction ds generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.all_cons,Bool.and_eq_true_iff,digit,decide_eq_true_eq] at valid
    have lt : x.toNat ≤ 57 := valid.1.2
    have h := ih valid.2 (10*acc + (x.toNat-48))
    rw [List.length_cons,Nat.pow_succ',← Nat.mul_assoc]
    exact Nat.lt_of_lt_of_le h (Nat.mul_le_mul_right _ (by omega))

theorem fits {ds} (ok : number ds) : decimal ds < 1000000000 := by
  simp only [number,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
  have bound := decimal_bound ds ok.1.2 0
  have power : 10^ds.length ≤ 10^9 := Nat.pow_le_pow_right (by decide) ok.1.1.2
  unfold decimal
  omega

def sourceOp (width : Nat) (a : Step) (v : Nat) :=
  let m := 2^width
  let n := decimal a.literal
  (if a.op == 42 then n*v else if a.op == 43 then n+v else m-v+n) % m

def machineOp {width} (a : Step) (v : BitVec width) :=
  let n := BitVec.ofNat width (decimal a.literal)
  if a.op == 45 then n - v else if a.op == 43 then n + v else n * v

theorem machine {width} (w : 32 ≤ width) {a : Step}
    (numberOK : number a.literal) (operator : supported a.op) (v : BitVec width) :
    (machineOp a v).toNat = sourceOp width a v.toNat := by
  have bound := fits numberOK
  have lim : 2^32 ≤ 2^width := Nat.pow_le_pow_right (by decide) w
  have literal : decimal a.literal % 2^width = decimal a.literal := Nat.mod_eq_of_lt (by omega)
  simp only [supported,Bool.or_eq_true,beq_iff_eq] at operator
  rcases operator with (mul|add)|sub
  · simp [machineOp,sourceOp,mul,BitVec.toNat_mul, literal]
  · simp [machineOp,sourceOp,add,BitVec.toNat_add, literal]
  · simp [machineOp,sourceOp,sub,BitVec.toNat_sub, literal]

-- A local read observes the most recent binding with that name. The
-- source has no escapes. The executable trace of writes is stronger than
-- the external observation and witnesses exactly-once initialization.
abbrev Store (width : Nat) := List (Bytes × BitVec width)

def run {w} (env : Store w) (prev : Bytes) : List Step → Option (BitVec w × List Bytes)
  | [] => do return (← env.lookup prev, [])
  | a::rest => do
    let input ← env.lookup prev
    let result := machineOp a input
    let r ← run ((a.localName,result)::env) a.localName rest
    return (r.1, a.localName::r.2)

theorem chain {w} (width : 32 ≤ w) {used steps} (ok : well used steps)
    {env : Store w} {prev : Bytes} {v} (bound : env.lookup prev = some v) :
    ∃ result, run env prev steps = some (result,steps.map Step.localName) ∧
      result.toNat = steps.foldl (fun x a => sourceOp w a x) v.toNat := by
  induction steps generalizing used prev env v with
  | nil => exact ⟨v,by simp [run,bound],rfl⟩
  | cons a rest ih =>
    simp only [well,Bool.and_eq_true_iff] at ok
    obtain ⟨⟨⟨⟨_,_⟩,num⟩,op⟩,tail⟩ := ok
    have first : ((a.localName,machineOp a v)::env).lookup a.localName =
        some (machineOp a v) := by simp
    obtain ⟨r,runTail,same⟩ := ih tail first
    exact ⟨r,by simp [run,bound,runTail], by rw [same,machine width num op,List.foldl_cons]⟩

theorem fresh {steps used} (ok : well used steps) :
    (steps.map Step.localName).Nodup ∧ ∀ x ∈ steps.map Step.localName, x ∉ used := by
  induction steps generalizing used with
  | nil => simp
  | cons a rest ih =>
    simp only [well,Bool.and_eq_true_iff] at ok
    obtain ⟨⟨⟨⟨_,unused⟩,_⟩,_⟩,tail⟩ := ok
    have prev := ih tail
    have head : a.localName ∉ used := by simpa using unused
    simp only [List.map_cons,List.nodup_cons,List.mem_cons]
    refine ⟨⟨fun h => prev.2 _ h (by simp),prev.1⟩,?_⟩
    rintro x (rfl|h)
    · exact head
    · exact fun bad => prev.2 x h (by simp [bad])

-- The source validity judgment is generative and independent of capture.
-- Only calls to the scalar and, for applications, the empty entry are public.
inductive Call (w : Nat) where
  | entry
  | invoke (value : BitVec w)

def permit {w} (library : Bool) : Call w → Prop
  | .entry => library = false
  | .invoke _ => True

abbrev Result := Option Int
def api (width : Nat) (lib : Bool) (f : File) :=
  (width,lib,f.pkg,f.symbol,f.param)

def sourceRun {w} (f : File) : Call w → Result
  | .entry => none
  | .invoke x =>
    let n := f.steps.foldl (fun v a => sourceOp w a v) x.toNat
    some (BitVec.ofNat w n).toInt

def targetRun {w} (f : File) : Call w → Option Result
  | .entry => some none
  | .invoke x => do
    let (r,_) ← run [(f.param,x)] f.param f.steps
    return some r.toInt

theorem execution {w lib f} (width : 32 ≤ w) (ok : admissible lib f) (call : Call w) :
    targetRun f call = some (sourceRun f call) := by
  cases call with
  | entry => rfl
  | invoke x =>
    have wf := (Bool.and_eq_true_iff.mp ok).2
    have first : [(f.param,x)].lookup f.param = some x := by simp
    obtain ⟨r, trace, value⟩ := chain width wf first
    simp [targetRun,sourceRun,trace,← value]

end ThorScalarExecution
