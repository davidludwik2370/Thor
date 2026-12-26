import ExitTrace

namespace Practical.Exit
open PartC Production Production.Native Production.Standard.Final
open Production.Standard.Provision.Process
set_option autoImplicit false

variable {cpu : Processor} {a : Attempt} {x : Input} {c : Argv.Command}
    {t : Receipt cpu}

def Seen (a : Attempt) (x : Input) (t : Receipt cpu) :=
  Occurs cpu (cpu.start (initial Revision.sources a x t.bin)) (empty x) t.last t.log

theorem same_output {tool i fs}
    (hit : observed a x t) (request : Client.Request x c .build)
    (built : Client.Built a.platform x c tool t.log t.code)
    (disk : Boundary.Correspondence.Retained x i c t.log fs) :
    t.code = 0 ∧ ∃ image, t.log.product = some image ∧
      Seen a x t (.linked image) ∧ Seen a x t (.published image) ∧
      Client.placed a.platform x c image.path ∧ External.imageAt fs image.path = some image := by
  obtain ⟨code,_,_,_,b,ok,pub⟩ := built
  have mem : b ∈ t.log.published := by simp [pub]
  exact ⟨code,b,ok.2.2.1,linked hit.2.1 ok.2.2.1 rfl,installed hit.2.1 mem rfl,
    ok.2.2.2.1,disk.1 request b mem⟩

theorem same_launch {tool} (hit : observed a x t)
    (spawned : Client.Ran a.platform x c tool t.log t.code) :
    ∃ image, t.log.product = some image ∧ Seen a x t (.linked image) ∧
      Seen a x t (.spawn ⟨image,x.cwd,c.arguments,x.stdin,true,true⟩) ∧
      ∀ child ∈ t.log.children, child.image = image ∧ child.cwd = x.cwd ∧
        child.argv = c.arguments ∧ child.stdin = x.stdin ∧ child.inheritStdout ∧ child.inheritStderr := by
  obtain ⟨_,_,_,b,ok,children⟩ := spawned
  refine ⟨b,ok.2.2.1,linked hit.2.1 ok.2.2.1 rfl,launched hit.2.1 (by simp [children]) rfl,?_⟩
  simp [children]

-- Local restriction on the parent instructions after handoff. Silent
-- housekeeping can take arbitrarily many steps. A successful code is
-- never an admissible terminal instruction on an abnormal notification.
def Relays (m : Parent) (msg : Notification) :=
  ∀ q n, m.step q msg = .exit n → match msg with
    | .exited v => n = v
    | .abnormal => n ≠ 0
    | .alive => False

theorem child_status {m : Parent} {q o code}
    (rule : Relays m (notify o)) (done : m.Stops (notify o) q code) :
    Client.shell o (some code) := by
  induction done with
  | more _ _ ih => exact ih
  | done out =>
    have step := rule _ _ out
    cases o with
    | finite _ status _ =>
      cases status <;> simp [Client.shell,notify] at step ⊢ <;> assumption
    | silent | infinite => contradiction

theorem no_substitute {u : Receipt cpu} (hit : observed a x t)
    (changed : u.log.product ≠ t.log.product ∨ u.last ≠ t.last ∨ u.code ≠ t.code ∨
      u.log.children ≠ t.log.children ∨ u.log.published ≠ t.log.published) :
    ¬observed a x u := by
  intro other
  cases identifies hit other
  simp at changed

theorem required {log : Record} {tool p n} (absent : log.product = none) :
    ¬Client.Built p x c tool log n ∧ ¬Client.Ran p x c tool log n := by
  simp [Client.Built,Client.Ran,Client.Product,absent]

-- A receipt is indexed by the boot observation, not a success token.
-- Distinct attempts may have observationally identical terminal logs.
def addressed (cpu : Processor) (a : Attempt) (x : Input)
    (evidence : Option (Invocation × Receipt cpu)) :=
  ∃ r, evidence = some (initial Revision.sources a x r.bin,r) ∧ observed a x r

theorem missing (cpu : Processor) (a x) : ¬addressed cpu a x none := by
  simp [addressed]

theorem wrong_boot {u : Invocation}
    (diff : u.attempt ≠ a ∨ u.args ≠ x.argv ∨ u.cwd ≠ x.cwd ∨ u.stdin ≠ x.stdin ∨
      u.input ≠ x.source ∨ u.overlays ≠ x.overlays ∨ u.executable ≠ t.bin) :
    ¬addressed cpu a x (some (u,t)) := by
  rintro ⟨r,h,_⟩
  cases h
  simp [initial] at diff

end Practical.Exit
