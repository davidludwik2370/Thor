import P3StageTests

namespace Production.Standard.Packages.Staged
open PartC Flow
open RequestTests (host)
open Reviewed.Tests (prepared ask)
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 35000000

-- Source identities survive reordering. The forward callee is resolved
-- before main, and the nested request before its consumer. None of the
-- three inactive sites appears in the trace or in residual runtime code.
example : proofRun.values = [
    (("from_helper","/p/main.thor",580,591), .number 2),
    (("main","/p/main.thor",223,242), .number 6),
    (("main","/p/main.thor",265,289), .number 8),
    (("main","/p/main.thor",256,290), .number 9),
    (("main","/p/main.thor",298,313), .flag false)] := by decide +kernel
example : (Stage.locations sourceGraph.code).length = 8 := by decide +kernel
example : (Stage.locations graph.code).isEmpty := by decide +kernel
example : (Stage.replay 1 (Stage.schedule sourceGraph.code)).isNone := by decide +kernel

def read (s : String) (args : List String := []) : Option Program := do
  let cmd ← Argv.parse ("build"::args)
  probe (Physical.effective (ask s .build)) host {(prepared s .build) with command := cmd} 1

def results (s : String) (args : List String := []) : Option (List Calls.Datum) := do
  let program ← read s args
  let result ← Stage.replay 120 (Stage.schedule program.code)
  return result.values.map Prod.snd

def failure (s : String) (args : List String := []) : Option (String × Site) := do
  let program ← read s args
  let why ← Stage.rejection 120 (Stage.schedule program.code)
  return (why.rule,why.location)

def sample (line : String) :=
  "package main\nimport \"core:fmt\"\ninc :: proc(x: int) -> int { return x + 1 }\nsq :: fn(x: int) -> int { x*x }\nmain :: proc() { " ++ line ++ " }\n"

def nested := sample "fmt.println(inc(sq(3)))"
example : results nested = some [.number 9] := by decide +kernel
example : results nested ["--comptime=required"] = some [] := by decide +kernel
example : results nested ["-debug"] = some [] := by decide +kernel
example : results nested ["--comptime=aggressive"] = some [.number 9,.number 10] := by decide +kernel
example : results nested ["-debug","--comptime=override"] = some [.number 9,.number 10] := by decide +kernel


def required : List String := ["--comptime=required"]
def forced := sample "fmt.println(#run inc(#run sq(3)))"
def kept := sample "fmt.println(#runtime inc(sq(3)))"
example : results forced required = some [.number 9,.number 10] := by decide +kernel
example : results forced = some [.number 9,.number 10] := by decide +kernel
example : results kept ["--comptime=aggressive"] = some [] := by decide +kernel
example : results kept ["--comptime=override"] = some [.number 9,.number 10] := by decide +kernel

def edited (x y : String) := Tests.substitute raw x y
def why (s : String) (args : List String := []) := (failure s args).map Prod.fst
def guarded (test : String) :=
  sample ("\n    x :> 3\n    " ++ test ++ " { fmt.println(#run inc(x)) }\n")
example : results (guarded "if sq(2) == 1") required = some [.number 4] := by decide +kernel
example : results (guarded "for sq(2) == 1") ["-debug"] = some [.number 4] := by decide +kernel
example : why (guarded "if sq(2) == 4") required = some "runtime-input" := by decide +kernel
example : why (guarded "if x == 0") required = some "runtime-input" := by decide +kernel
example : results (guarded "if x == 0 && false") required = some [] := by decide +kernel
example : why (guarded "if x == 0 || true") = some "runtime-input" := by decide +kernel
example : why (edited "is_zero(1)" "is_zero(0)") = some "runtime-input" := by decide +kernel
example : why (edited "false &&" "true &&") = some "runtime-input" := by decide +kernel
example : why (edited "for false" "for true") = some "runtime-input" := by decide +kernel
example : why (edited "x + #run inc(1)" "x + #runtime inc(1)") = some "runtime-barrier" :=
  by decide +kernel

example : Stage.restore .int [] = none := by decide +kernel
example : Stage.restore .int [Pilot.encode 2,Pilot.encode 7] = none := by decide +kernel
example : Stage.restore .bool [Pilot.encode 2] = none := by decide +kernel
example : Stage.restore .bool [⟨"bool",[2],[]⟩] = none := by decide +kernel
example : Stage.restore .int [⟨"int",[7],[]⟩] = none := by decide +kernel
example : Stage.restore .bool [⟨"bool",[1],[]⟩] = some (.flag true) := by decide +kernel


-- Change one literal. A previously inactive use of an immutable runtime
-- binding is now a required operand. The failure points to the read,
-- independently of the helper, the enclosing condition and the binding.
def active := edited "is_zero(1)" "is_zero(0)"
def atRead : Cause := ⟨"comptime","runtime-input",("/p/main.thor",341,345),[]⟩
def activeInput := prepared active .build
def activeWorld := Physical.effective (ask active .build)
def activeProgram := (probe activeWorld host activeInput 1).getD ⟨[],[],[],[]⟩

theorem activated : probe activeWorld host activeInput 1 = some activeProgram := by
  have ok : (probe activeWorld host activeInput 1).isSome := by decide +kernel
  unfold activeProgram
  cases h : probe activeWorld host activeInput 1 <;> simp_all

theorem refused {env : Scope.Equipment} (more : Source) {a} (act : a ∈ [.build,.run,.vet])
    (ready : env host (Scope.profile host (prepared active a).command)) :
    Reviewed.standard env more host (ask active a) =
      some ((prepared active a).settings host,.invalid atRead []) := by
  have select : Scope.Entry env host (ask active a) (prepared active a) := by
    refine ⟨?_,Reference.Tests.store (Reference.Tests.byteValues _) _,
      by simp [prepared,Reference.Tests.selected],ready⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at act
    rcases act with rfl|rfl|rfl <;> decide +kernel
  have eq : Reviewed.canonical (prepared active a) = activeInput := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at act
    rcases act with rfl|rfl|rfl <;> rfl
  have other : Reference.readFile host (prepared active a) = none ∧
      Blocks.recognize host (prepared active a) = none := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at act
    rcases act with rfl|rfl|rfl <;> decide +kernel
  have single : Calls.recognize host activeInput = none := by decide +kernel
  have diskEq : Physical.effective (ask active a) = activeWorld := by
    funext q
    cases q <;> rfl
  have hit : probe (Physical.effective (ask active a)) host (Reviewed.canonical (prepared active a)) 1 =
      some activeProgram := by rw [diskEq,eq]; exact activated
  have clean : activeProgram.code.flatMap (fun f => f.2.errors) = [] := by decide +kernel
  have bad : Stage.rejection 160 (Stage.schedule activeProgram.code) = some atRead := by decide +kernel
  rw [chosen select other.1 other.2 (by rw [eq]; exact single) hit]
  simp only [Program.plan,clean,Stage.rejects bad,Option.map_some]

theorem blocked {t : Tools} {more : Source} {a : Attempt} {act}
    (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (member : act ∈ [.build,.run,.vet]) (ready : Calls.Tests.supports t active act) :
    ∃ ds : List Notice, ∃ log n, ds.map cause = [atRead] ∧ OriginalReport (ask active act) ds ∧
      Client.Exit t.processor a (ask active act) (.refused ds) log n ∧ Client.Refused log n := by
  have bad := refused (env := t.equipment) more member ready
  rw [← platform] at bad
  have req : Client.Request (ask active act) (prepared active act).command act := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl <;> exact ⟨by decide +kernel,rfl,rfl⟩
  obtain ⟨_,report⟩ := correct.invalid _ _ _ _ _ fair bad
  obtain ⟨ds,log,n,failed,original,exited,refusal⟩ := correct.rejected _ _ _ _ _ _ _ fair bad member req
  rcases report with ⟨other,denied,why,_⟩ | ⟨generationOnly,_⟩
  · rw [failed] at denied
    cases denied
    exact ⟨ds,log,n,why,original,exited,refusal⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl <;>
      simp [generation,ask,Reference.Tests.request,ThorShipPlan.name] at generationOnly

end Production.Standard.Packages.Staged
