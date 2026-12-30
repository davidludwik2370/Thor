import FnPolicy
import FnProofChecks

namespace Practical.CheckedFn.PolicyChecks
open PartC Production Production.Standard Production.Standard.General
open Practical.Cleanup Order Program Cases Guards Practical.Calls Example
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

def file (name mark : String) : ThorFrontDiscovery.Entry :=
  ⟨"/p",name,ThorInput.word ("package p" ++ mark ++ "\nget::fn(xs:[]u8, i:int)->u8 {xs[i]}\n")⟩
def thor := file "read.thor" ""
def marked := file "old.thor" " /*odin-bounds*/"
def files := [thor,marked]
def config (flags : List String) (fs := files) : Option Profile.Mode := do
  let active ← Source.FileRules.pages {disk := fs,system := "darwin",arch := "arm64"} fs
  return Profile.fromFiles active (← Argv.parse ("run"::"."::flags))

def site (e : ThorFrontDiscovery.Entry) : Site := ("/p/" ++ e.name,e.raw.length-7,e.raw.length-2)
def header : Sequence := ⟨allocated.1,4,2⟩

def outcome (m : Profile.Mode) (p : Site) (a : Sequence) (i : Int) :=
  match indexed m p 0 a i with
  | some (.action (.read _ off _)) => some (some off)
  | some .trap => some none
  | _ => none

def classify (e : ThorFrontDiscovery.Entry) (flags : List String := []) (fs := files) :=
  (config flags fs).bind fun m => outcome m (site e) header (-1)

-- declaringFile
#guard classify thor == some (some 6) && classify marked == some none &&
  classify thor [] [marked,thor] == some (some 6) && classify marked [] [marked,thor] == some none &&
  classify thor ["--odin-compatible"] == some none && classify marked ["-disable-assert"] == some none

-- noDefaultPolicy
#guard (classify thor [] [marked]).isNone && (classify thor [] [thor,thor]).isNone &&
  (classify thor ["-no-bounds-check"]).isNone &&
  classify thor ["--","-no-bounds-check"] == some (some 6) &&
  (config []).any (fun m => (outcome m ("/p/read.thor",40,1) header 0).isNone &&
    (outcome m ("/p/read.thor",0,10000) header 0).isNone)

def onMode := {ProofChecks.policy with assertions := true}
def offMode := ProofChecks.policy

-- byteWidth
#guard outcome onMode defaultSite header (-4) == some (some 0) &&
  outcome onMode defaultSite header 3 == some (some 6) &&
  outcome offMode defaultSite header (-5) == some none &&
  outcome offMode defaultSite {header with count := 0} 0 == some none &&
  outcome onMode defaultSite {header with stride := 0} (-1) == some (some 0) &&
  (outcome offMode defaultSite {header with stride := 4} 0).isNone

def retainedRead (effect : Cmd) (after : Cmd) (i : Int := -1) :=
  let firstWindow := (claim empty 2 0 (Program.payload 8)).1
  (readAfter offMode defaultSite first 0 effect ⟨firstWindow,4,2⟩ i).any fun read =>
    Policy.test offMode empty {} false 80 (seq [one first,one second,bind dest first,read,after])

-- savedAlias
#guard retainedRead (bind first second) (seq [free dest,free second]) &&
  !(retainedRead (seq [free first,bind first second]) (free second)) &&
  !(retainedRead (.action (.relocate first 8)) (seq [free first,free second])) &&
  retainedRead (free first) (free second) 4

def condition (m : Profile.Mode) :=
  seq [one first,bind second first,free first,
    assertion m (seq [touch second,.action (.mark 0 true)]) 0]

-- elided
#guard !(Policy.test onMode empty {} false 50 (condition onMode)) &&
  Policy.test offMode empty {} false 50 (condition offMode) &&
  !(Policy.test {offMode with checked := false} empty {} false 50 .skip) &&
  (config ["-disable-assert"]).any (fun m => !m.assertions && m.checked)

def panicPath (b : Bool) :=
  seq [one first,.register (.release second none),.action (.mark 3 b),
    optional 3 (touch second),touch second]

-- abortStops
#guard verify (panicPath false) && !(verify (panicPath true)) &&
  !(verify (seq [touch first,panicPath false])) &&
  !(verify (.flag 1 true .skip .trap)) &&
  verify (.choose (panicPath false) shared)

def request (n : Int) (width : Nat) (service : Bool) :=
  seq [allocate first 42 8 n width service,touch second]

-- mandatory
#guard verify (request (-1) 1 true) && verify (request 5 2 true) &&
  verify (request (2^64) (2^64) true) && verify (request 3 1 false) &&
  !(verify (request 4 2 true)) && !(verify (request 2 0 true)) &&
  verify (seq [allocate first 1 8 4 2 true,touch first,free first])

def call : Staging.Call := ⟨true,true,true,true,1,true,false,[.allocation]⟩

-- phaseChoice
#guard Staging.schedule .normal true true .optional call == .retain &&
  Staging.schedule .normal false true .optional call == .execute .value &&
  Staging.schedule .normal true true .explicitValue call == .execute .value &&
  Staging.schedule .normal true false .explicitValue call == .omit &&
  Staging.schedule .normal false true .constant {call with effects := [.unknownTarget]} == .reject &&
  Staging.schedule .override false true .statement {call with effects := [.io]} == .reject

end Practical.CheckedFn.PolicyChecks
