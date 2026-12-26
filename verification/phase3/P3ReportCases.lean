import P3ReportCommand
import P3RetryCases
import P3DeclCases
import P3VetReplayTests

namespace Production.Delivery.Child.Report.Tests
open PartC Routing Routing.Tests
open ThorFrontResolve (spelling)
open Child.Decl.Tests (key source block project bundle origin missing)
open Child.Tests (service sample)
open Vetting.Replay.Tests (plain openReport)
set_option autoImplicit false
set_option maxRecDepth 45000
set_option maxHeartbeats 12000000

def warning : Entry :=
  {level := some "warning", atSite := .source (Child.Decl.Tests.origin 24),
   messages := some [some "'x' declared but not used"]}
def fromVet := {warning with stage := some "vet", code := some "thor/unused"}
def trouble := {warning with level := some "error"}
def uncertain := {fromVet with code := some "thor/correction-unknown",hasFix := true}
def firstTry : Transcript := ⟨[warning],none,0⟩
def analysis : AnalysisRows := ⟨[fromVet],[fromVet]⟩
def asBuild : Argv.Command := ⟨.build,".",[⟨"--vet=unused",none⟩],[],[]⟩
def asRun := {asBuild with action := ThorShipPlan.Action.run}
def quiet : Settings := {flags := ["-ignore-warnings","-warnings-as-errors"]}
def loud : Settings := {flags := ["-warnings-as-errors"]}

example : result quiet [warning,trouble] = [trouble] := by decide +kernel
example : result loud [warning] = [trouble] := by decide +kernel
example : result quiet [uncertain] = [{uncertain with level := some "info"}] := by decide +kernel
example : (result {quiet with detail := .error} [uncertain]).map Entry.level =
    [some "error"] := by decide +kernel
example : (result {quiet with json := true} [uncertain]).map Entry.hasFix = [false] :=
  by decide +kernel
example : (result {loud with collected := true} [uncertain]).map Entry.reason =
    [some "correction-validation"] := by decide +kernel
example : (prepare .error {uncertain with help := some "help", messages := some [some "what",none,some "help"]}).lines = ["what","help"] := by decide +kernel
example : (hint {fromVet with messages := some [none,some "budget"]}).1 =
    "ownership-contract" := by decide +kernel
example : (hint {fromVet with messages := some [some "may hit work limit"]}).1 =
    "analysis-limit" := by decide +kernel
example : jsonOutput {plain with options := [⟨"--diagnostic-format",some "json"⟩]} :=
  by decide +kernel
example : ¬jsonOutput {plain with options :=
    [⟨"-json-errors",none⟩,⟨"--diagnostic-format",some "text"⟩]} := by decide +kernel
example : mode {plain with options :=
    [⟨"--unverified=error",none⟩,⟨"--unverified=summary",none⟩]} = .summary := by decide +kernel
example : mode {plain with options := [⟨"--cache-dir",some "--unverified=error"⟩]} = .summary :=
  by decide +kernel

-- Warning removal precedes promotion, but ordinary native errors remain.
example : finalRows plain firstTry analysis = [fromVet] := by decide +kernel
example : finalRows asRun firstTry analysis = [fromVet] := by decide +kernel
example : finalRows asBuild firstTry analysis = [{fromVet with level := some "error"}] :=
  by decide +kernel
example : finalRows asBuild {firstTry with emitted := [trouble]} analysis =
    [{fromVet with level := some "error"}] := by decide +kernel
example : join plain {firstTry with emitted := [trouble]} analysis = [fromVet,trouble] :=
  by decide +kernel
example : join plain {firstTry with backend := 1} analysis = [warning] := by decide +kernel
example : result {} [{fromVet with messages := some [some "Syntax Warning: 'x' declared but not used"]}, warning] = [fromVet] :=
  by decide +kernel
example : (result {} [warning,{warning with atSite := {}},
    {warning with atSite := {file := some "",offset := some 0}}]).length = 3 := by decide +kernel
example : observed plain firstTry analysis (some openReport) 0 := by
  refine ⟨by decide +kernel,by decide +kernel,?_,by decide +kernel⟩
  intro v hv
  cases hv
  decide +kernel
example : compilerExit 0 [trouble] (some .unsafeCode) = 1 := rfl
example : compilerExit 0 [warning] (some .unsafeCode) = 3 := rfl
example : compilerExit 2 [trouble] (some .unsafeCode) = 2 := rfl

def unused : Capture := {status := .exit 1,stderr := spelling "{\"errors\":[{\"type\":\"error\",\"pos\":{\"file\":\"/out/main.odin\",\"offset\":34},\"msgs\":[\"'x' declared but not used\"]}]}"}
def last : Capture := {status := .exit 0,stderr := spelling "{\"errors\":[{\"type\":\"info\",\"msgs\":[\"last\"]}],\"information\":\"tail\"}"}
def src := {bundle block 34 24 with flags := (image "build").flags}
def next := [(key,spelling "package p\nf :: proc() { if true { x := 1\n_ = 0\n } }\n")]
def host : Services := {service false with
  project := fun _ _ _ => Child.Decl.Tests.project source
  parser := missing
  launch := fun _ _ n _ _ _ => if n == 0 then some unused else some last}

def read := replay host sample 0 building src
def log := [(building,src.files),(building,next)]
def info : Entry := {level := some "info", messages := some [some "last"]}

def updated : Bundle :=
  {src with files := next, origins := Remap.rebuild src (patches [⟨key,"x",34,40,Child.Decl.Tests.origin 24,false,true,none⟩])}

theorem recoveredRow : (host.batch sample 0 building src unused (document building unused)).warnings =
    [warning] := by decide +kernel

theorem harvested (more) :
    read ((building,src.files)::more) =
      (replay host sample 1 building updated more).map (·.prepend [warning]) := by
  have receipt : capture host sample 0 building src = some unused := by
    simp only [capture,src,image,parse,Start.decode,List.cons_append,List.nil_append,Options.decodeExact]
    rfl
  have ok : (Flags.bind (integration host)).run sample 0 building src = .edits updated := by
    have called : (Flags.bind (integration host)).run sample 0 building src =
        (respond host sample 0 building src unused).reply := by
      simp only [Flags.bind,backend,response,Routing.prepare,integration,Flags.adapter,Flags.options,observe,
        src,image,parse,Start.decode,List.cons_append,List.nil_append,Options.decodeExact]
      rfl
    have packet : Output.rows (document building unused) =
        [⟨"error",some key,some 34,[Child.Decl.Tests.unusedX]⟩] := by decide +kernel
    rw [called]
    let ds : List Row := [⟨"error",some key,some 34,[Child.Decl.Tests.unusedX]⟩]
    let loc : Local := ⟨key,"x",34,40,Child.Decl.Tests.origin 24,false,true,none⟩
    have sites : (ds.filter (·.kind == "error")).mapM
        (candidate src (host.declarations sample 0 src)) = some [loc] := by decide +kernel
    have changeFile : repair src ds (host.declarations sample 0 src) = some updated := by
      simp only [repair,sites]
      rfl
    have finished : choose (host.inputs sample.platform src).raw building unused ds =
        .finished := by decide +kernel
    change Output.rows (document building unused) = ds at packet
    simp only [respond,packet,conclude,finished,changeFile]
    rfl
  rw [read,replay]
  have fixed : (building,src.files) = (building,src.files ++ src.resources) := rfl
  simp only [ite_eq_left fixed,receipt,ok,recoveredRow]

theorem finished (more) :
    read ((building,src.files)::(building,next)::more) =
      if more.isEmpty then some ⟨[warning,info],some "tail",0⟩ else none := by
  have receipt : capture host sample 1 building updated = some last := by
    simp only [capture,updated,src,image,parse,Start.decode,List.cons_append,List.nil_append,Options.decodeExact]
    rfl
  have ok : (Flags.bind (integration host)).run sample 1 building updated = .accepted := by
    simp only [Flags.bind,backend,response,Routing.prepare,integration,Flags.adapter,Flags.options,observe,respond,Services.diagnostics,warningFlags,
      updated,src,image,parse,Start.decode,List.cons_append,List.nil_append,Options.decodeExact]
    rfl
  have fixed : (building,next) = (building,updated.files ++ updated.resources) := rfl
  rw [harvested,replay]
  simp only [ite_eq_left fixed,receipt,ok]
  cases more <;> rfl

example : read log = some ⟨[warning,info],some "tail",0⟩ := finished []
example : read log.reverse = none := by decide +kernel
example : read [(building,src.files)] = none := by rw [harvested]; rfl
example : read (log ++ [(building,next)]) = none := finished [_]
example : read [(building,src.files),(building,src.files)] = none := by
  rw [harvested]; decide +kernel
example : read [(building,src.files),(checking,next)] = none := by
  rw [harvested]; decide +kernel

end Production.Delivery.Child.Report.Tests
