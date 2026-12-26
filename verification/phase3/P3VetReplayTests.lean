import P3VetDelivery
import P3ClientTests

namespace Production.Vetting.Replay.Tests
open PartC Native Client.Tests
set_option autoImplicit false
set_option maxRecDepth 10000

def plain : Argv.Command := ⟨.vet,".",[],[],[]⟩
def shows := {plain with options := [⟨"--unverified=summary",none⟩,⟨"--unverified",none⟩]}
def hides := {plain with options := [⟨"--unverified",none⟩,⟨"--unverified=summary",none⟩]}
def arg := {plain with options := [⟨"--cache-dir",some "--unverified"⟩]}
def reason : Reason := ("search stopped",some readSite)
def openReport : Report :=
  ⟨.undetermined,[],1,0,0,0,[],{analysisOf [.blocked] with reasons := [reason]}⟩

-- A checked application need not have a closed path search. The
-- displayed reason cannot be invented for a successful search.
example : consistent plain openReport := by decide +kernel
example : consistent arg openReport := by decide +kernel
example : consistent hides openReport := by decide +kernel
example : ¬consistent shows openReport := by decide +kernel
example : consistent shows {openReport with shown := [reason]} := by decide +kernel
example : ¬consistent shows {openReport with shown := [("other",none)]} := by decide +kernel
example : ¬consistent plain {openReport with gaps := 2} := by decide +kernel
example : ¬consistent plain {openReport with analysis :=
    {openReport.analysis with reasons := [("",none)]}} := by decide +kernel
example : ¬consistent plain {openReport with analysis :=
    {openReport.analysis with visits := [.ended]}} := by decide +kernel
example : ¬consistent plain {openReport with analysis :=
    {openReport.analysis with visits := [.invariant]}} := by decide +kernel

-- Dedupe reasons at (message, file, offset), not by span alone.
def two (extra : Reason) : Report :=
  {openReport with gaps := 2, analysis := {openReport.analysis with reasons := [reason,extra]}}
example : ¬consistent plain (two ("search stopped",some ("main.thor",46,67))) := by decide +kernel
example : consistent plain (two ("other reason",some readSite)) := by decide +kernel
example : consistent plain (two ("search stopped",none)) := by decide +kernel
example : consistent plain (two ("search stopped",some ("other.thor",46,51))) := by decide +kernel

def forks : List Visit := List.replicate 16 .fork ++ List.replicate 16 .ended
example : run (analysisOf forks) = none := by decide +kernel
example : run (analysisOf (forks ++ [.budget])) = some .unresolved := by decide +kernel
example : run (analysisOf (forks ++ [.invariant])) = some .invariant := by decide +kernel
example : run (analysisOf (forks ++ [.ended])) = none := by decide +kernel
example : run (analysisOf (forks ++ [.violation [readSite]])) = none := by decide +kernel
example : run (analysisOf [.fork,.ended,.ended]) = some .exhausted := by decide +kernel
example : run (analysisOf [.fork,.blocked,.ended]) = some .unresolved := by decide +kernel
example : run (analysisOf [.fork,.ended,.blocked]) = some .unresolved := by decide +kernel
example : run (analysisOf [.fork,.blocked,.invariant]) = none := by decide +kernel
example : run (analysisOf [.fork,.ended,.budget]) = none := by decide +kernel
example : run (analysisOf [.ended,.invariant]) = none := by decide +kernel
example : run (analysisOf [.ended,.ended]) = none := by decide +kernel
example : run (analysisOf [.violation []]) = none := by decide +kernel
example : run (analysisOf [.violation [readSite],.ended]) = none := by decide +kernel
example : run {analysisOf [] with mains := 0} = some .unresolved := by decide +kernel
example : run {analysisOf [.ended] with mains := 2} = none := by decide +kernel

-- A later startup failure retracts the entire prospective trace.
def missed := {witness.analysis with startup := false,reasons := [reason]}
example : ¬consistent plain {witness with analysis := missed} := by decide +kernel
example : consistent plain {openReport with analysis := missed} := by decide +kernel
example : ¬consistent plain {openReport with analysis := missed,trace := witness.trace} := by
  decide +kernel
example : ¬consistent plain {witness with trace := [releaseSite,readSite]} := by decide +kernel
example : ¬consistent {plain with flags := ["-no-bounds-check"]} witness := by decide +kernel
example : consistent plain {witness with gaps := 1, analysis :=
    {witness.analysis with visits := [.fork,.blocked,.violation witness.trace],
                           reasons := [reason]}} := by decide +kernel

-- Cleanup findings, even repeated ones, are independent of safety.
def mixed : Report :=
  {fallbackReport with
    leaks := 1, possibleLeaks := 2, cleanupStops := 3
    analysis := {fallbackReport.analysis with cleanup :=
      [.possible,.definite,.cleanupStop,.possible,.cleanupStop,.cleanupStop]}}
example : consistent plain mixed := by decide +kernel
example : ¬consistent plain {mixed with leaks := 2} := by decide +kernel
example : ¬consistent plain {mixed with cleanupStops := 0,possibleLeaks := 5} := by decide +kernel
example : ¬consistent plain {mixed with gaps := 3,cleanupStops := 0} := by decide +kernel

-- Correct bookkeeping alone can never convert an illegal access to safe.
example : ¬Sound (exampleSource true) mixed 0 := by
  intro good
  exact incompatible good.2.2.2 actualTrace

-- Nor is an arbitrary open verdict enough when the recorded proof closed.
example : Sound (exampleSource false) openReport 0 := ⟨rfl,rfl,by decide⟩
example : ¬consistent plain {openReport with analysis := {openReport.analysis with
    visits := [.fork,.ended,.ended]}} := by decide +kernel

-- These describe flag eligibility, not the admissibility of the program
-- or any permission to add Odin options to the standalone output.
open Configuration in
example : eligible {plain with flags := ["-file","-define:X=1","-disable-assert",
    "-thread-count:8","-strict-style","-error-pos-style:odin"]} := by decide +kernel
open Configuration in
example : [testMode,"-define:ODIN_TEST=1","-no-type-assert","-no-bounds-check",
    "-no-entry-point","-collection:demo=.","-debug-extra","-unknown"].all
    (fun flag => !eligible {plain with flags := [flag]}) := by decide +kernel

def custom := {shows with flags := ["-collection:demo=.","-no-type-assert"]}
def config : Report :=
  let why := Configuration.reasons custom
  {openReport with gaps := 2,shown := why,analysis :=
    {analysisOf [.ended] with preflight := false, reasons := why}}

example : consistent custom config := by decide +kernel
example : ¬consistent custom witness := by decide +kernel
example : ¬consistent custom {config with shown := []} := by decide +kernel
example : ¬consistent custom {config with shown := config.shown.reverse,analysis :=
    {config.analysis with reasons := config.shown.reverse}} := by decide +kernel
example : ¬consistent custom {config with gaps := 1,shown := [reason],analysis :=
    {config.analysis with reasons := [reason]}} := by decide +kernel
example : ¬consistent custom {config with analysis :=
    {config.analysis with preflight := true,startup := false}} := by decide +kernel
example : Configuration.messages {custom with flags :=
    ["-build-mode:test","-build-mode:test","-no-bounds-check","-no-bounds-check"]} =
    [Configuration.testMessage,"-no-bounds-check: " ++ Configuration.bounds ++ "."] :=
  by decide +kernel

end Production.Vetting.Replay.Tests
