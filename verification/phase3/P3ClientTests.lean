import P3Transfer

/- Counterexamples to shortcuts at the command boundary. These tests do
   not assume the existence of a proof about the current compiler. -/
namespace Production.Client.Tests
open PartC Native Vetting Standard
set_option autoImplicit false

theorem regularBuild (x : Input) (arg : x.argv = ["build"]) :
    Request x ⟨.build,".",[],[],[]⟩ .build := by
  unfold Request
  rw [arg]
  exact ⟨by decide +kernel,rfl,rfl⟩

theorem regularRun (x : Input) (arg : x.argv = ["run","--","two words","--extra"]) :
    Request x ⟨.run,".",[],[],["two words","--extra"]⟩ .run := by
  unfold Request
  rw [arg]
  exact ⟨by decide +kernel,rfl,rfl⟩

theorem regularVet (x : Input) (arg : x.argv = ["vet"]) :
    Request x ⟨.vet,".",[],[],[]⟩ .vet := by
  unfold Request
  rw [arg]
  exact ⟨by decide +kernel,rfl,rfl⟩

example : ordinary ⟨.vet,".",[⟨"--apply",none⟩],[],[]⟩ = false := by decide +kernel
example : ordinary ⟨.vet,".",[⟨"--diagnostic-format",some "json"⟩],[],[]⟩ = true := by decide +kernel
example : ordinary ⟨.build,".",[],["-build-mode:obj"],[]⟩ = false := by decide +kernel
example : outFlags ["-file","-out:a b=c"] = ["a b=c"] := by decide +kernel
example (t : Tools) : t.paths = Odin.Paths.collections := rfl

def command : ThorShipCall.Call := ("odin",["build","/tmp/app","-out:/tmp/result"],[])
def image : Binary := ⟨"/tmp/result",[1,2]⟩
def old : Binary := ⟨image.path,[1,3]⟩
def child : Spawn := ⟨image,"/tmp",[],[],true,true⟩
def link := record (record {} (.select [] [] [])) (.invoke command)
def compiled := record link (.linked image)
def wrong := record compiled (.spawn {child with image := old})

example : compiled.product = some image := rfl
example : (record compiled (.select [] [] [])).product = none := rfl
example : (record compiled (.invoke command)).product = none := rfl
example : (record (record link .abandon) (.linked image)).product = none := rfl
example : (record compiled (.linked old)).fault.isSome = true := rfl
example : (record compiled (.published old)).fault.isSome = true := by decide +kernel
example : (record compiled (.published image)).fault = none := by decide +kernel
example : wrong.fault.isSome = true := by decide +kernel
example : (record compiled (.spawn child)).fault = none := by decide +kernel

theorem duplicate (p x c tool n) :
    ¬Ran p x c tool (record (record compiled (.spawn child)) (.spawn child)) n := by
  intro valid
  have bad : 2 = 1 := (runOnce valid).1
  contradiction

example (h : Shared) : shell (.finite [] (.exit 17) h) (some 17) := rfl
example (h : Shared) : ¬shell (.finite [] (.exit 17) h) (some 0) := by
  change (some (0 : Int)) ≠ some 17
  decide
example : ¬shell (.silent []) (some 0) := nofun
example (es : Nat → Effect) : shell (.infinite es) none := rfl

def releaseSite : Site := ("main.thor",107,116)
def callSite : Site := ("main.thor",118,132)
def readSite : Site := ("main.thor",46,51)
def alloc := claim ⟨Literal.initial,1⟩ 7 42 ⟨"u8",[33],[]⟩
def view : Window := {alloc.1 with mutable := false, owner := none}
def freed := retire alloc.2 alloc.1.base
def recycled := (claim freed 7 43 ⟨"u8",[44],[]⟩).2

theorem releaseOk : legal alloc.2 (.release alloc.1) := by
  exact ⟨⟨rfl,rfl,⟨42,rfl,rfl⟩,⟨_,rfl,rfl⟩⟩,by simp [freeOfLoans,alloc,claim,Literal.initial]⟩
example : legal alloc.2 (.read view 0 1) := ⟨_,rfl⟩
example : ¬legal alloc.2 (.write view 0 1) := fun h => Bool.noConfusion h.1
example : ¬legal alloc.2 (.release view) := fun h => Bool.noConfusion h.1.2.1
example : ¬legal alloc.2 (.read view 1 1) := by rintro ⟨_,h⟩; contradiction
example : ¬legal freed (.read view 0 1) := by rintro ⟨_,h⟩; contradiction
theorem expired : ¬legal recycled (.read view 0 1) := by rintro ⟨_,h⟩; contradiction

inductive Action (bad : Bool) : Nat → Option Site → Option Access → Nat → Prop
  | release : Action bad 0 (some releaseSite) (some (.release alloc.1)) 1
  | call : Action bad 1 (some callSite) none 2
  | access : bad = true → Action bad 2 (some readSite) (some (.read view 0 1)) 3

def exampleSource (bad : Bool) : Source where
  State := Nat
  initial n := n = 0
  heap n := if n == 0 then alloc.2 else recycled
  step := Action bad

theorem noRead : Safe (exampleSource false) := by
  refine ⟨⟨(0 : Nat),rfl⟩,?_⟩
  intro q hist reached site op r step
  change Action false q site (some op) r at step
  cases step with
  | release => exact releaseOk
  | access impossible => contradiction

theorem called : Vetting.Reach (exampleSource true) (2 : Nat) [releaseSite,callSite] := by
  have zero : Vetting.Reach (exampleSource true) (0 : Nat) [] := .start rfl
  have one : Vetting.Reach (exampleSource true) (1 : Nat) [releaseSite] :=
    .next (site := some releaseSite) (op := some (.release alloc.1)) zero
      (Action.release) (by rintro _ h; cases h; exact releaseOk)
  exact .next (site := some callSite) (op := none) one Action.call (by simp)

def analysisOf (visits : List Visit) : Analysis := ⟨1,true,visits,true,[],[]⟩
def witness : Report :=
  let tr := [releaseSite,callSite,readSite]
  ⟨.unsafeCode,tr,0,0,0,0,[],analysisOf [.violation tr]⟩
theorem actualTrace : Failure (exampleSource true) witness.trace :=
  ⟨(2 : Nat),_,readSite,.read view 0 1,(3 : Nat),[releaseSite,callSite],called,
    Action.access rfl,trivial,expired,rfl,List.Sublist.refl _⟩

theorem endsHere {xs} (h : Failure (exampleSource true) xs) : xs.getLast? = some readSite := by
  obtain ⟨q,hist,site,op,r,_,_,step,_,illegal,rfl,_⟩ := h
  change Action true q (some site) (some op) r at step
  cases step with
  | release => exact (illegal releaseOk).elim
  | access => simp

example : ¬Failure (exampleSource true) [readSite,callSite] := by
  intro h
  have wrongSite := endsHere h
  contradiction

example : ¬Safe (exampleSource true) := fun h => incompatible h actualTrace
example : Sound (exampleSource true) witness 3 := ⟨rfl,actualTrace⟩
example : ¬Sound (exampleSource true) witness 0 := fun h => (by decide : (0:Int) ≠ 3) h.1
example : Sound (exampleSource false) ⟨.safe,[],0,4,8,0,[],analysisOf [.ended]⟩ 0 := ⟨rfl,rfl,rfl,noRead⟩
example : Sound (exampleSource true) ⟨.undetermined,[],1,0,0,0,[],analysisOf [.blocked]⟩ 0 := ⟨rfl,rfl,by decide⟩
example : ¬Sound (exampleSource true) ⟨.undetermined,[],0,0,0,0,[],analysisOf [.blocked]⟩ 0 :=
  fun h => Nat.lt_irrefl _ h.2.2
example : ¬Safe {(exampleSource false) with initial := fun _ => False} := by
  rintro ⟨⟨_,h⟩,_⟩
  exact h

def analysis := record {link with vetting := true} (.verdict witness)
example : reportedViolation analysis 3 = true := by decide +kernel
example : reportedViolation (record link (.verdict witness)) 3 = false := rfl
example : reportedViolation (record analysis (.verdict witness)) 3 = false := by decide +kernel
example : reportedViolation (record analysis .issued) 3 = false := rfl
example : reportedViolation analysis 1 = false := rfl
example : ∃ y, finalize analysis 3 none = .done y := ⟨_,rfl⟩
example : Vetted (exampleSource true) ⟨.vet,".",[],[],[]⟩ analysis 3 :=
  ⟨rfl,rfl,rfl,rfl,witness,rfl,⟨rfl,actualTrace⟩,by intro h; contradiction,by decide +kernel⟩

-- Correlate the final report of any *actual* run with the independent
-- standard. Replaying the compiler to obtain a preferable verdict cannot
-- establish this conclusion.
theorem reported {book t a x opts b c log n result r}
    (proof : Obligations book t) (fair : Schedule.Fair a.choices)
    (valid : book a.platform x = some (opts,.valid b)) (req : Request x c .vet)
    (seen : Exit t.processor a x result log n) (issued : log.reports = [r]) :
    Sound b.memory r n ∧ (r.verdict = .safe → "-no-bounds-check" ∉ c.flags) ∧
      Replay.consistent c r := by
  obtain ⟨_,_,_,_,_,_,_,recorded,_,_,_,_,_,reports,ok⟩ :=
    (discharge proof).vet a x opts b c fair valid req
  obtain ⟨rfl,rfl,_⟩ := unique seen recorded
  cases List.cons.inj (issued.symm.trans reports) |>.1
  exact ok

-- The trace can omit a call frame while retaining the order of the
-- displayed sites. It cannot turn an unresolved operation into a fault.
theorem shortened : Failure (exampleSource true) [releaseSite,readSite] := by
  have zero : Shown (exampleSource true) (0 : Nat) [] := .start rfl
  have one : Shown (exampleSource true) (1 : Nat) [releaseSite] :=
    .showSite (site := releaseSite) (op := some (.release alloc.1)) zero
      Action.release (by rintro _ h; cases h; exact releaseOk)
  have two : Shown (exampleSource true) (2 : Nat) [releaseSite] :=
    .skip (site := some callSite) (op := none) one Action.call (by simp)
  exact shownFailure (s := exampleSource true) (trace := [releaseSite]) (op := .read view 0 1) (site := readSite)
    (r := (3 : Nat)) two (Action.access rfl) trivial expired

-- Successive reads can continue forever. A separate bad branch exists
-- at an unreachable odd state. An invariant proves that every reachable
-- access uses the original generation without exploring the iterations.
inductive Loop : Nat → Option Site → Option Access → Nat → Prop
  | again (n : Nat) : Loop (2*n) (some readSite) (some (.read view 0 1)) (2*(n+1))
  | other : Loop 1 (some readSite) (some (.read view 1 1)) 1

def evenLoop : Source where
  State := Nat
  initial n := n = 0
  heap _ := alloc.2
  step := Loop

theorem wholeLoop : Safe evenLoop := by
  apply byInvariant (inv := fun (n : Nat) => ∃ k, n = 2*k)
  refine ⟨⟨(0 : Nat),rfl⟩,fun _ h => ⟨0,h⟩,?_⟩
  rintro q ⟨k,eq⟩ site op r step
  change Loop q site op r at step
  cases step with
  | again n =>
    refine ⟨?_,n+1,rfl⟩
    rintro _ h
    cases h
    exact ⟨_,rfl⟩
  | other => omega

def gapSource : Source where
  State := Unit
  initial _ := True
  heap _ := alloc.2
  step _ _ op _ := op = some .unsupported

example : ¬ Safe gapSource :=
  stops (s := gapSource) (q := ()) (r := ()) (site := none) (.start trivial) rfl
example (xs) : ¬Failure gapSource xs := by
  rintro ⟨q,hist,site,op,r,prior,_,step,yes,_⟩
  change some op = some Access.unsupported at step
  cases step
  exact yes

def mixed : Evidence (exampleSource true) witness where
  startup := true
  search := .split .gap (.candidate true)
  fallback := false
  closed := by intro _ h; cases h with | split x _ => cases x
  alternative := by intro _ h; contradiction
  witnessed := fun _ _ => actualTrace

example : Sound (exampleSource true) witness 3 := justified (e := mixed) rfl rfl
example : ¬Emitted witness 0 := by change (0 : Int) ≠ 3; decide

def fallbackReport : Report := ⟨.safe,[],0,0,0,0,[],analysisOf [.invariant]⟩
def fallback : Evidence evenLoop fallbackReport where
  startup := true
  search := .gap
  fallback := true
  closed := fun _ _ => wholeLoop
  alternative := fun _ _ => wholeLoop
  witnessed := by intro _ h; cases h

example : Sound evenLoop fallbackReport 0 := justified (e := fallback) rfl ⟨rfl,rfl,rfl⟩
example : ¬matchesReport {fallback with fallback := false, alternative := fun _ _ => wholeLoop} := by
  have h : label (VetVerdict.decideProject true false false false) ≠ .safe := by decide +kernel
  intro ok
  exact h ok.symm

end Production.Client.Tests
