import ThorHandoffAgreement
import ThorHandoffRust

/- Last Rust observations, under the ordinary build's path, regular-file
   and environment normalization. Keep the raw argument list until after
   validation. A retry can only append the two backend recovery switches. -/
namespace ThorHandoffNative
open ThorScalar (Bytes ascii text admissible)
open ThorSharedRoute (command present scope)
open ThorHandoffAgreement (Candidate candidate delivered handoff)
open ThorIndexPublish (Tracked)
set_option maxRecDepth 16000

def object := ["-build-mode:obj","-no-entry-point","-use-single-module"]

def mode (flags : List String) : Option Bool :=
  let lib := flags.take 3 == object
  let extra := if lib then flags.drop 3 else flags
  if extra.all (["-o:speed","-o:size","-o:none","-disable-assert","-no-bounds-check",
      "-no-type-assert"].contains ·) then some lib else none

def select (flags : List String) (digest s : Bytes) : Option Bytes := do
  let lib ← mode flags
  if s.length > 65536 || !(ascii "package ").isPrefixOf s then return ← none
  ThorHandoffProgram.expected lib digest s

-- In the normalized request there is exactly one physical Thor source.
-- Prove the fast filters cannot silently turn off a required comparison.
theorem selected (lib digest s) :
    select (ThorSharedRoute.flags lib) digest s = ThorHandoffProgram.expected lib digest s := by
  have flag : mode (ThorSharedRoute.flags lib) = some lib := by cases lib <;> decide
  rw [select,flag]
  simp only [bind,Option.bind]
  split
  · next bad =>
    cases h : ThorHandoffProgram.expected lib digest s with
    | none => rfl
    | some out =>
      obtain ⟨len,f,_,rfl,_⟩ := ThorHandoffProgram.recognized.mp h
      have start : (ascii "package ").isPrefixOf (text .thor lib f) := by
        rw [List.isPrefixOf_iff_prefix]
        simp only [text,List.append_assoc]
        exact ⟨_,rfl⟩
      simp [Nat.not_lt.mpr len,start] at bad
  · rfl

def allowed (retry : Bool) (tail : List String) : Bool :=
  tail.isEmpty || (retry && [["-thread-count:1"],["-use-single-module"],
    ["-thread-count:1","-use-single-module"],["-use-single-module","-thread-count:1"]].contains tail)

def invocation (flags : List String) :=
  ["build","out"] ++ flags ++ ["-collection:__thor_project=out",
    "-collection:__thor_runtime=runtime","-collection:thor=runtime",
    "-json-errors","-out:bin","-max-error-count:10000"]

def commandOK (flags : List String) (retry : Bool) (call : ThorShipCall.Call) : Bool :=
  let args := invocation flags
  call.1 == "odin" && call.2.2.isEmpty &&
    call.2.1.take args.length == args && allowed retry (call.2.1.drop args.length)

def check (flags : List String) (retry : Bool) (s out : Bytes) (a : Candidate) : Bool :=
  decide (a.inputs = [("pilot.thor",s)]) && commandOK flags retry a.call &&
    decide (a.outputs = [("pilot.odin",out)])

def recover (a : Candidate) (extra : List String) : Candidate :=
  {a with call := (a.call.1,a.call.2.1 ++ extra,a.call.2.2)}

theorem checked (lib retry s out a) :
    check (ThorSharedRoute.flags lib) retry s out a = true ↔
      ∃ tail, allowed retry tail ∧ a = recover (candidate lib s out) tail := by
  have actual : command lib = ("odin",invocation (ThorSharedRoute.flags lib),[]) := by
    cases lib <;> rfl
  obtain ⟨ins,⟨program,args,env⟩,outs⟩ := a
  simp only [check,commandOK,candidate,recover,actual,Bool.and_eq_true_iff,beq_iff_eq,decide_eq_true_eq,
    List.isEmpty_iff,Candidate.mk.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hi,⟨⟨⟨hp,he⟩,prefixEq⟩,ok⟩⟩,ho⟩
    refine ⟨_,ok,hi,⟨hp,?_,he⟩,ho⟩
    exact (List.take_append_drop _ args).symm.trans (congrArg (· ++ _) prefixEq)
  · rintro ⟨tail,ok,rfl,⟨rfl,rfl,rfl⟩,rfl⟩
    simp [ok]

def submit (lib : Bool) (digest s : Bytes) (retry : Bool) (actual : Candidate) : Option Candidate :=
  let flags := ThorSharedRoute.flags lib
  match select flags digest s with
  | none => some actual
  | some out => if check flags retry s out actual then some actual else none

theorem first (lib digest s actual) :
    submit lib digest s false actual = handoff lib digest s actual := by
  cases h : ThorHandoffProgram.expected lib digest s with
  | none => simp [submit,selected,h,handoff,ThorHandoffAgreement.inspect]
  | some out =>
    have e : check (ThorSharedRoute.flags lib) false s out actual = true ↔
        actual = candidate lib s out := by
      rw [checked]
      simp [allowed,recover,candidate]
    simp [submit,selected,h,handoff,ThorHandoffAgreement.inspect,e]

theorem production {lib f w d} (ok : admissible lib f)
    (size : (text .thor lib f).length ≤ 65536) (files : present w (text .thor lib f))
    (managed : Tracked scope d) (digest es slot actual result) :
    submit lib digest (text .thor lib f) false actual = some result ↔
      actual = result ∧ delivered lib digest (text .thor lib f) w d es slot result := by
  rw [first,ThorHandoffAgreement.enforced ok size files managed digest es slot]

theorem retries {lib f w d} (ok : admissible lib f)
    (size : (text .thor lib f).length ≤ 65536) (files : present w (text .thor lib f))
    (managed : Tracked scope d) (digest es slot actual) :
    submit lib digest (text .thor lib f) true actual = some actual ↔
      ∃ base tail, delivered lib digest (text .thor lib f) w d es slot base ∧
        allowed true tail ∧ actual = recover base tail := by
  have e := (ThorHandoffProgram.recognized (digest:=digest)).mpr ⟨size,f,ok,rfl,rfl⟩
  simp only [submit,selected,e,ite_eq_left_iff,reduceCtorEq,imp_false,checked,
    ← ThorHandoffAgreement.correspondence ok size files managed,ThorHandoffAgreement.active ok size,
    Option.some.injEq,decide_eq_true_eq]
  rw [show ∀ p : Prop, (¬¬p) ↔ p from fun p => ⟨Classical.byContradiction,fun h nh => nh h⟩]
  constructor
  · rintro ⟨tail,h,a⟩
    exact ⟨_,tail,rfl,h,a⟩
  · rintro ⟨_,tail,rfl,h,a⟩
    exact ⟨tail,h,a⟩

end ThorHandoffNative
