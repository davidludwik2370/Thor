import P3ChildAccount
import P3RoutingCases
import P3NativeFlagCases

namespace Production.Delivery.Child.Tests
open PartC Routing Routing.Tests
open ThorShipCall (Call retry)
open ThorFrontResolve (spelling)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def quiet : Capture := {status := .unixSegmentation}
def ok : Capture := {status := .exit 0}
def link : Capture := {status := .exit 1, stderr := spelling "linker\nduplicate symbol pkg::foo:proc(int)\n"}
def dup : Row := ⟨"error",none,none,["linker\nduplicate symbol pkg::foo:proc(int)\n"]⟩
def removed : Row := ⟨"error",none,none,
  ["  Error(031): helper.obj: relocating against symbol that is in a removed section (symbol: .rdata, reloc-section: .text 0x1)"]⟩
def located : Row := ⟨"error",some "main.odin",none,["expected identifier"]⟩

example : choose false building quiet [] = .serial := by decide +kernel
example : choose false checking quiet [] = .serial := by decide +kernel
example : choose false (command "run" []) quiet [] = .failed := by decide +kernel
example : choose false (command "test" []) quiet [] = .failed := by decide +kernel
example : choose true building quiet [] = .failed := by decide +kernel
example : choose false building {quiet with stderr := [65]} [] = .failed := by decide +kernel
example : choose false building {quiet with stdout := [65]} [] = .failed := by decide +kernel
example : choose false building {quiet with timedOut := true} [] = .failed := by decide +kernel
example : choose false building {quiet with oversized := true} [] = .failed := by decide +kernel
example : choose false building {quiet with status := .abnormal} [] = .failed := by decide +kernel
example : choose false (command "build" ["-thread-count:8"]) quiet [] = .failed :=
  by decide +kernel
example : choose false (serialCall building) quiet [] = .failed := by decide +kernel
example : choose false (retry building) quiet [] = .serial := by decide +kernel
example : choose false (serialCall building) link [dup] = .modules := by decide +kernel
example : choose false (retry building) link [dup] = .finished := by decide +kernel
example : choose false checking link [removed] = .modules := by decide +kernel
example : choose false checking link [removed,located] = .finished := by decide +kernel
example : choose false checking link [dup,{located with kind := "warning"}] = .modules :=
  by decide +kernel
example : choose false checking link [dup,{located with offset := some 14}] = .finished :=
  by decide +kernel
example : choose false checking link [{dup with messages := ["duplicate symbol\n::s:proc("]}] =
    .finished := by decide +kernel
example : choose false checking {link with status := .exit 0} [dup] = .finished := by decide +kernel
example : choose false checking {link with stderr := []} [dup] = .finished := by decide +kernel
example : choose true checking link [dup] = .finished := by decide +kernel

def combined := retry (serialCall building)
def reversed := serialCall (retry building)
example : combined ≠ reversed := by decide +kernel
example : Adjusted building combined :=
  .serial (by decide +kernel) (.modules (by decide +kernel) (.same _))
example : Adjusted building reversed :=
  .modules (by decide +kernel) (.serial (by decide +kernel) (.same _))
example : choose false combined quiet [] = .failed := by decide +kernel
example : choose false reversed quiet [] = .failed := by decide +kernel
example : choose false combined link [dup] = .finished := by decide +kernel
example : choose false reversed link [dup] = .finished := by decide +kernel

def fixture := image "run" ["-debug"]
def initialJob : Job := ⟨false,0,building,fixture,[]⟩
def platform := {RequestTests.host with tools := [(building.1,[7,8])]}
def sample := {attempt with platform}
def settings : Flags.Inputs :=
  {Flags.Tests.minimal with output := custom.output, environment := custom.environment}
def service (serialFirst : Bool) : Services where
  inputs _ _ := settings
  launch bytes _ n cwd c files :=
    if bytes == [7,8] && cwd == "/src" && files == fixture.files then
      if n == 0 && c == building then some (if serialFirst then quiet else link)
      else if n == 1 && c == (if serialFirst then serialCall building else retry building)
        then some (if serialFirst then link else quiet)
      else if n == 2 && c == (if serialFirst then combined else reversed) then some ok
      else none
    else none
  project _ _ _ := ⟨"",[],[],[],[]⟩
  parser _ _ := none
  sources _ _ := {}

def receipt (first : Bool) :=
  let second := if first then serialCall building else retry building
  let last := if first then combined else reversed
  finish fixture (some last) [(building,fixture.files),(second,fixture.files),(last,fixture.files)]

theorem launchThree (first : Bool) :
    execute (sender (Flags.bind (integration (service first)))) sample fixture =
      .done (receipt first) := by
  let next := initialJob.again (if first then serialCall building else retry building) fixture
  let last := next.again (if first then combined else reversed) fixture
  apply reached
  refine .next (t := Cursor.command initialJob) ?_
    (.next (t := Cursor.retrying initialJob (if first then .serial else .collision)) ?_
    (.next (t := Cursor.command next) ?_
    (.next (t := Cursor.retrying next (if first then .collision else .serial)) ?_
    (.next (t := Cursor.command last) ?_
    (.next (t := Cursor.retrying last .accepted) ?_ (.halt ?_))))))
  · let api := Flags.bind (integration (service first))
    let r := api.request platform fixture
    have made : ThorShipCall.call r.1 r.2 = some building ∧ r.2.raw = false := by
      simp only [r,api,Flags.bind,backend,prepare,Flags.adapter,Flags.options,fixture,image,
        parse,Start.decode,List.cons_append,List.nil_append,Options.decodeExact]
      cases first <;> decide +kernel
    change start api sample fixture = _
    change (match ThorShipCall.call r.1 r.2 with
      | none => _
      | some c => Move.next (Cursor.command ⟨r.2.raw,0,c,fixture,[]⟩)) = _
    rw [made.1,made.2]
    rfl
  all_goals cases first <;> first
    | rfl
    | simp only [Bool.false_eq_true,ite_false,sender,react,Flags.bind,Flags.adapter,Flags.options,backend,response,prepare,
        integration,observe,next,last,Job.again,initialJob,fixture,image,parse,Start.decode,
        List.cons_append,List.nil_append,Options.decodeExact,respond,conclude,choose,retrySerial,
        show serialAllowed building = true by decide +kernel,
        show serialAllowed (retry building) = true by decide +kernel] <;> rfl

example : ∃ c, Ledger (service true) sample 0 c fixture [] (receipt true) := by
  rcases checked (launchThree true) with head | path
  · cases head.1
  · exact path

end Production.Delivery.Child.Tests
