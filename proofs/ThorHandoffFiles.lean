import ThorHandoffInstalled

/- File observations at the two Rust loops. A non-file, an excluded
   source and a failed read must not accidentally become a successful
   empty file. Normalize only the installation-specific path names. -/
namespace ThorHandoffFiles
open ThorScalar (Bytes admissible text)
open ThorHandoffAgreement (delivered)
open ThorSharedRoute (present scope flags)
open ThorHandoffNative (submit select check)
open ThorIndexPublish (Tracked)
set_option maxRecDepth 12000

-- The Project collection also holds SDK declarations added by the
-- resolver. An excluded or non-Thor project input fails the comparison.
inductive Input where
  | shared
  | invalid
  | file (path : String) (raw : Bytes)
  deriving DecidableEq

-- Output enumeration ignores unrelated names, but never a nonregular
-- entry with an Odin extension or a missing payload.
inductive Entry where
  | unrelated
  | invalid
  | odin (path : String) (raw : Bytes)
  deriving DecidableEq

def project : List Input → Option (List (String × Bytes))
  | [] => some []
  | .shared :: xs => project xs
  | .invalid :: _ => none
  | .file p s :: xs => (project xs).map ((p,s) :: ·)

def disk : List Entry → Option (List (String × Bytes))
  | [] => some []
  | .unrelated :: xs => disk xs
  | .invalid :: _ => none
  | .odin p s :: xs => (disk xs).map ((p,s) :: ·)

-- Rust stops as soon as the second project input is seen.
def inputs (s : Bytes) (found : Bool) : List Input → Bool
  | [] => found
  | .shared :: xs => inputs s found xs
  | .invalid :: _ => false
  | .file p raw :: xs =>
    !found && p == "pilot.thor" && raw == s && inputs s true xs

def inventory (out : Bytes) (found : Bool) : List Entry → Bool
  | [] => found
  | .unrelated :: xs => inventory out found xs
  | .invalid :: _ => false
  | .odin p raw :: xs =>
    !found && p == "pilot.odin" && inventory out true xs &&
      raw.length == out.length && raw == out

theorem inputs_iff (s found xs) :
    inputs s found xs = true ↔
      project xs = some (if found then [] else [("pilot.thor",s)]) := by
  induction xs generalizing found with
  | nil => cases found <;> simp [inputs,project]
  | cons a xs ih =>
    cases a with
    | shared => exact ih found
    | invalid => simp [inputs,project]
    | file p raw =>
      cases found <;> cases e : project xs <;> simp [inputs,project,ih,e]

theorem inventory_iff (out found xs) :
    inventory out found xs = true ↔
      disk xs = some (if found then [] else [("pilot.odin",out)]) := by
  induction xs generalizing found with
  | nil => cases found <;> simp [inventory,disk]
  | cons a xs ih =>
    cases a with
    | unrelated => exact ih found
    | invalid => simp [inventory,disk]
    | odin p raw =>
      cases found <;> cases e : disk xs <;> simp [inventory,disk,ih,e] <;> grind

-- The launch check takes the actual rows, not an assumed correct
-- projection. A mismatch, including a malformed inventory, stops it.
def launch (lib : Bool) (digest s : Bytes) (xs : List Input)
    (c : ThorShipCall.Call) (ys : List Entry) : Bool :=
  match select (flags lib) digest s with
  | none => true
  | some out =>
    inputs s false xs && ThorHandoffNative.commandOK (flags lib) false c &&
      inventory out false ys

theorem launch_iff {lib f w d} (ok : admissible lib f)
    (size : (text .thor lib f).length ≤ 65536) (files : present w (text .thor lib f))
    (managed : Tracked scope d) (digest es slot xs c ys) :
    launch lib digest (text .thor lib f) xs c ys = true ↔
      ∃ ins outs, project xs = some ins ∧ disk ys = some outs ∧
        delivered lib digest (text .thor lib f) w d es slot ⟨ins,c,outs⟩ := by
  have expected := (ThorHandoffProgram.recognized (digest:=digest)).mpr ⟨size,f,ok,rfl,rfl⟩
  have model (ins outs) := ThorHandoffNative.production ok size files managed digest es slot
    ⟨ins,c,outs⟩ ⟨ins,c,outs⟩
  simp only [true_and,eq_self] at model
  simp only [launch,ThorHandoffNative.selected,expected,Bool.and_eq_true_iff,inputs_iff,
    inventory_iff,← model]
  simp [submit,ThorHandoffNative.selected,expected,check]
  grind

open ThorHandoffAgreement (candidate)
open ThorSharedRoute (request)
open ThorHandoffNative (commandOK allowed recover)
open ThorHandoffPrefix (salt)
set_option maxRecDepth 16000

-- Normalized read_dir entries. Ignore non-source names and non-files.
-- Neither the selected syntax tree nor an inventory from the cache is
-- used to discover whether this build requires the check.
inductive Local where
  | unrelated
  | odin
  | thor (raw : Bytes)

def listing : List Local → List (Option Bytes)
  | [] => []
  | .unrelated :: xs => listing xs
  | .odin :: xs => none :: listing xs
  | .thor s :: xs => some s :: listing xs

def scan (seen : Option Bytes) : List Local → Option Bytes
  | [] => seen
  | .unrelated :: xs => scan seen xs
  | .odin :: _ => none
  | .thor s :: xs => if seen.isSome || s.length > 65536 then none else scan (some s) xs

theorem remaining (s xs) :
    scan (some s) xs = some s ↔ listing xs = [] := by
  induction xs with
  | nil => simp [scan,listing]
  | cons x xs ih => cases x <;> simp [scan,listing,ih]

theorem discovered {s : Bytes} (size : s.length ≤ 65536) {xs}
    (one : listing xs = [some s]) : scan none xs = some s := by
  induction xs with
  | nil => simp [listing] at one
  | cons x xs ih =>
    cases x with
    | unrelated => exact ih one
    | odin => simp [listing] at one
    | thor raw =>
      simp [listing] at one
      obtain ⟨rfl,empty⟩ := one
      simp [scan,Nat.not_lt.mpr size,remaining,empty]

-- get_envs returns explicit overrides, including removals. The inherited
-- environment is a platform contract. Normalize only a configured SDK
-- mirror and do not silently drop any other change.
abbrev Overrides := List (String × Option String)
def configured (root : Option String) : Overrides :=
  root.toList.map fun path => ("ODIN_ROOT",some path)

def attempt (lib : Bool) (digest : Bytes) (entries : List Local) (xs : List Input)
    (sdk cwd : Option String) (delta : Overrides) (retry : Bool)
    (program : String) (args : List String) (ys : List Entry) : Bool :=
  match scan none entries with
  | none => true
  | some raw =>
    match select (flags lib) digest raw with
    | none => true
    | some out =>
      inputs raw false xs && commandOK (flags lib) retry (program,args,[]) &&
        delta == configured sdk && cwd.isNone && inventory out false ys

-- No success or activation premise. Inspect the original directory,
-- project inputs, physical output list and actual invocation, including
-- retries. Identify the base command by the general build relation.
theorem attempt_iff {lib f w d entries} (ok : admissible lib f)
    (size : (text .thor lib f).length ≤ 65536) (files : present w (text .thor lib f))
    (managed : Tracked scope d) (one : listing entries = [some (text .thor lib f)])
    (digest es slot xs sdk cwd delta retry program args ys) :
    attempt lib digest entries xs sdk cwd delta retry program args ys = true ↔
      delta = configured sdk ∧ cwd = none ∧
      ∃ ins outs base tail, project xs = some ins ∧ disk ys = some outs ∧
        delivered lib digest (text .thor lib f) w d es slot base ∧
        allowed retry tail ∧
        ThorHandoffAgreement.Candidate.mk ins (program,args,[]) outs = recover base tail := by
  have expected := (ThorHandoffProgram.recognized (digest:=digest)).mpr ⟨size,f,ok,rfl,rfl⟩
  simp only [attempt,discovered size one,ThorHandoffNative.selected,expected,
    Bool.and_eq_true_iff,inputs_iff,inventory_iff,beq_iff_eq,Option.isNone_iff_eq_none,
    ← ThorHandoffAgreement.correspondence ok size files managed,
    ThorHandoffAgreement.active ok size,Option.some.injEq,decide_eq_true_eq]
  have eq (ins outs) := ThorHandoffNative.checked lib retry (text .thor lib f)
    (ThorSharedOutput.full (salt digest (text .thor lib f)) lib f) ⟨ins,(program,args,[]),outs⟩
  simp only [ThorHandoffNative.check,Bool.and_eq_true_iff,decide_eq_true_eq] at eq
  constructor
  · rintro ⟨⟨⟨⟨hi,hc⟩,he⟩,hd⟩,ho⟩
    obtain ⟨tail,valid,h⟩ := (eq _ _).mp ⟨⟨rfl,hc⟩,rfl⟩
    exact ⟨he,hd,_,_,_,tail,hi,ho,rfl,valid,h⟩
  · rintro ⟨he,hd,ins,outs,base,tail,hi,ho,rfl,valid,h⟩
    obtain ⟨⟨rfl,hc⟩,rfl⟩ := (eq ins outs).mpr ⟨tail,valid,h⟩
    exact ⟨⟨⟨⟨hi,hc⟩,he⟩,hd⟩,ho⟩

-- One permissible output, for every invocation. Even a successful
-- retry is constrained to the same project snapshot and the same bytes.
theorem directory {lib f w d entries} (ok : admissible lib f)
    (size : (text .thor lib f).length ≤ 65536) (files : present w (text .thor lib f))
    (managed : Tracked scope d) (one : listing entries = [some (text .thor lib f)])
    (digest es slot) (W : Type) (h) :
    let s := text .thor lib f
    ∃ out, delivered lib digest s w d es slot (candidate lib s out) ∧
      ThorBoundary.Refines (ThorScalarDelivery.source 64 W)
        (ThorSharedOutput.targetFile 64 W (salt digest s) (ThorSharedOutput.shadowed f))
        (request lib h) s out ∧
      ∀ xs sdk cwd delta retry program args ys,
        attempt lib digest entries xs sdk cwd delta retry program args ys = true ↔
          delta = configured sdk ∧ cwd = none ∧
          project xs = some [("pilot.thor",s)] ∧ disk ys = some [("pilot.odin",out)] ∧
          ∃ tail, allowed retry tail ∧ (program,args,[]) =
            (recover (candidate lib s out) tail).call := by
  obtain ⟨out,built,only,behavior⟩ := ThorHandoffInstalled.unique ok size files managed digest es slot W h
  refine ⟨out,built,behavior,?_⟩
  intro xs sdk cwd delta retry program args ys
  rw [attempt_iff ok size files managed one digest es slot]
  constructor
  · rintro ⟨he,hd,ins,outs,base,tail,hi,ho,model,valid,hc⟩
    have pass := (ThorHandoffNative.production ok size files managed digest es slot base base).mpr
      ⟨rfl,model⟩
    obtain ⟨rfl,_⟩ := (only base base).mp pass
    simp only [recover,candidate,ThorHandoffAgreement.Candidate.mk.injEq] at hc
    obtain ⟨rfl,eq,rfl⟩ := hc
    exact ⟨he,hd,hi,ho,tail,valid,eq⟩
  · rintro ⟨he,hd,hi,ho,tail,valid,hc⟩
    exact ⟨he,hd,_,_,_,tail,hi,ho,built,valid,by rw [hc]; rfl⟩

end ThorHandoffFiles
