import ThorHandoffPrefix
import ThorScalarRust

/- An independent, executable specification of the last comparison.
   Only the input is parsed. Nothing in the candidate is erased. -/
namespace ThorHandoffProgram
open ThorScalar
open ThorSharedOutput (pre full shadowed)
open ThorHandoffPrefix (salt)
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

inductive Part where
  | bytes (s : String)
  | prefixName
  | param
  | qualify
  | site (obj app : String)
  | validator

open Part
def parts := ThorStructured.validatorParts.map (List.map Nat.toUInt8)

def eval (p : Bytes) (f : File) (lib : Bool) : Part → Bytes
  | .bytes s => ascii s
  | .prefixName => p
  | .param => f.param
  | .qualify => if shadowed f then p ++ ascii "builtin." else []
  | .site a b => ascii (if lib then a else b)
  | .validator => List.intercalate p parts

def before : List Part :=
  let call := [prefixName,bytes "pure_validate_4f53cda18c2baa0c("]
  let args := [bytes ",true,false,0,\" [",prefixName,bytes "pure_type_site_"]
  call ++ [qualify,bytes "type_of(",param,bytes "),false"] ++ args ++
    [site "5_10]\")\n\n" "3_8]\")\n\n"] ++
    call ++ [bytes "int,true"] ++ args ++ [site "5_13]\")\n\n" "3_11]\")\n\n"]

def after : List Part :=
  [bytes "\n",validator,bytes "\n",bytes "\nimport ",prefixName,
   bytes "meta \"base:intrinsics\"",bytes "\n",bytes "\nimport ",prefixName,
   bytes "builtin \"base:builtin\"",bytes "\n",bytes "\nimport ",prefixName,
   bytes "pure \"__thor_runtime:pure\"",bytes "\n"]

theorem mapped (sep : List Nat) (xs : List (List Nat)) :
    (List.intercalate sep xs).map Nat.toUInt8 =
      List.intercalate (sep.map Nat.toUInt8) (xs.map (List.map Nat.toUInt8)) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b bs =>
      rw [List.intercalate_cons_cons,List.map_append,List.map_append,ih]
      simp only [List.map_cons,List.intercalate_cons_cons]

theorem trailer (s f lib) :
    after.flatMap (eval (pre s) f lib) = ThorSharedOutput.trailer s := by
  have ident : ((pre s).map UInt8.toNat).map Nat.toUInt8 = pre s := by
    simp [List.map_map,Function.comp_def,Nat.toUInt8]
  unfold ThorSharedOutput.trailer ThorStructured.trailer ThorStructured.validator
  simp [List.map_append,mapped,ident,List.append_assoc]
  simp only [after,List.flatMap_cons,List.flatMap_nil,eval,parts,List.append_nil]
  rfl

def render (s : Bytes) (lib : Bool) (f : File) :=
  let hdr := ThorScalarRust.header.flatMap (ThorScalarRust.value f .odin lib ThorScalarRust.empty [])
  let start := hdr ++ before.flatMap (eval (pre s) f lib)
  ThorScalarRust.loop f .odin lib start f.param f.steps ++ after.flatMap (eval (pre s) f lib)

theorem rendered (s lib f) : render s lib f = full s lib f := by
  have first : ThorScalarRust.header.flatMap (ThorScalarRust.value f .odin lib ThorScalarRust.empty []) =
      ThorSharedOutput.header lib f := by
    simp [ThorScalarRust.header,ThorScalarRust.value,ThorSharedOutput.header,afterPackage,
      introText,List.append_assoc]
  have checks : before.flatMap (eval (pre s) f lib) =
      ThorSharedOutput.guards s lib (shadowed f) f.param := by
    simp [before,eval,ThorSharedOutput.guards,List.append_assoc]
  unfold render full
  dsimp only
  rw [trailer,first,checks,ThorScalarRust.machine_loop,ThorScalarNative.appended]

def expected (lib : Bool) (digest raw : Bytes) : Option Bytes := do
  if raw.length > 65536 then return ← none
  let f ← ThorScalarNative.file lib raw
  if !ThorScalarNative.guardFile lib f || ThorScalarRust.printFile f lib .thor != raw then return ← none
  return render (salt digest raw) lib f

theorem recognized {lib digest raw out} : expected lib digest raw = some out ↔
    raw.length ≤ 65536 ∧ ∃ f, admissible lib f ∧ text .thor lib f = raw ∧
      full (salt digest raw) lib f = out := by
  constructor
  · unfold expected
    split
    · simp
    · next h =>
      cases e : ThorScalarNative.file lib raw with
      | none => simp
      | some f =>
        simp only [bind,Option.bind,ThorScalarNative.checked e,ThorScalarRust.printed]
        split
        · simp
        · next no =>
          simp at no
          intro eq
          exact ⟨Nat.le_of_not_gt h,f,no.1,no.2,(rendered ..).symm.trans (Option.some.inj eq)⟩
  · rintro ⟨size,f,ok,rfl,rfl⟩
    have e := ThorScalarNative.complete ok
    simp [expected,Nat.not_lt.mpr size,e,ThorScalarNative.checked e,ok,ThorScalarRust.printed,rendered]

end ThorHandoffProgram
