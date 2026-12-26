import P3Invoke

namespace Production.Standard.Provision.Tests
open PartC RequestTests
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

def tools (files : Tree) := {host with tools := files}

example : defaultTool host = "/env/odin" := by decide +kernel
example : defaultTool {host with environment := []} = "/installed/odin" := by decide +kernel
example : defaultTool {host with environment := [],resources := fun _ => none} = "odin" := by decide +kernel
example : (Argv.parse ["build","--odin=/chosen"]).map (Origins.tool host) =
    some "/chosen" := by decide +kernel
example : (Argv.parse ["run","--","--odin=/ignored"]).map (Origins.tool host) =
    some "/env/odin" := by decide +kernel

example : binary (tools [("x",[256]),("o",[0,255])]) "o" = some [0,255] := by decide +kernel
example : binary (tools [("o",[0,255])]) "x" = none := by decide +kernel
example : binary (tools [("",[0])]) "" = none := by decide +kernel
example : binary (tools [("o",[])]) "o" = none := by decide +kernel
example : binary (tools [("o",[0,256])]) "o" = none := by decide +kernel
example : binary (tools [("o",[1]),("o",[2])]) "o" = none := by decide +kernel
example : binary (tools [("o",[1]),("o",[1])]) "o" = none := by decide +kernel

def reader : Reader := fun _ _ _ _ _ => .done none
def call : ThorShipCall.Call := ("o",["check","."],[])

example : ThorShipReads.run (fun _ => none) (engine reader (tools []) "." call []) = none := rfl
example : ThorShipReads.run (fun _ => none) (engine reader (tools [("o",[0])]) "." call []) =
    some none := rfl

-- A bad launch is terminal even if there is no selected tree yet.
example (h : Host) (q : h.State) :
    advance (h := h) (some "wrong") (.next (some (.invoke call)) q) =
      .fault "unexpected Odin executable" := rfl
example (h : Host) (q : h.State) :
    advance (h := h) none (.next (some (.invoke call)) q) =
      .fault "unexpected Odin executable" := rfl
example (h : Host) (q : h.State) :
    advance (h := h) (some "o") (.next (some (.invoke call)) q) =
      .next (some (.invoke call)) ⟨some "o",q⟩ := rfl

-- Regression for the original boundary. An empty installation could
-- discharge every ordinary service law without running the compiler.
theorem emptyBoundary (t : Tools) (disabled : ∀ p q, ¬t.equipment p q) : Primary.Tasks t := by
  apply Primary.exactTasks.mp
  intro a x c opt d _ known _ _
  have src := known (fun _ _ => .reject ⟨"","",("",0,0),[]⟩ [])
  obtain ⟨i,entry,_⟩ := Reviewed.domain.mp (Option.isSome_iff_exists.mpr ⟨_,src⟩)
  exact (disabled _ _ entry.2.2.2).elim

theorem cannotDisable (s : System) :
    ¬∀ p q, ¬s.tools.equipment p q := by
  intro disabled
  have cmd := Installation.Floor.argsOk (mode (act := .vet) (by simp [Primary.member]))
  exact disabled _ _ (baseline s cmd.2 rfl)

theorem compilerRequired (s : System)
    (missing : s.native.rust (kit s.depot.site) Revision.sources Native.buildArgs = none) :
    ¬Primary.Settled s.tools := by
  intro success
  obtain ⟨⟨_,existsBuild⟩,_⟩ := exercised (s := s) (Primary.exactTasks.mp success) [] (fun _ => []) []
  rw [missing] at existsBuild
  contradiction

end Production.Standard.Provision.Tests
