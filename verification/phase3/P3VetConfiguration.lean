import P3Native
import P3Argv

/- Configuration limits of the reviewed analyzer. These rules do not
   restrict the source domain or the standalone Odin collection policy.
   A gap is an explanation for uncertainty, never a source error. -/
namespace Production.Vetting.Configuration
open PartC Native
set_option autoImplicit false

def individual := ["-debug","-disable-assert","-json-errors","-strict-style",
  "-terse-errors","-ignore-warnings","-warnings-as-errors","-show-timings",
  "-show-more-timings","-vet","-file"]

def families := ["-o:","-thread-count:","-max-error-count:","-error-pos-style:",
  "-vet-","-out:"]

def covered (flag : String) :=
  individual.contains flag ||
    (!flag.startsWith "-define:ODIN_" && flag.startsWith "-define:") ||
    families.any (fun head => flag.startsWith head)

def testMode := "-build-mode:test"

def testMessage :=
  "The native test runner chooses entry points and can run tests concurrently. Its scheduling and shared storage are outside the single-threaded proof."
def bounds := "dynamic indices can access storage without a checked bounds trap"
def noEntry := "there is no closed executable entry point"
def other := "its effects on the entry point, runtime or checked accesses are outside the proof"

def objection (flag : String) : Option String :=
  if covered flag || flag == testMode then none else
    let why := if flag == "-no-bounds-check" then bounds else
      if flag == "-no-entry-point" then noEntry else other
    some (flag ++ ": " ++ why ++ ".")

def messages (c : Argv.Command) :=
  ((if c.testing then [testMessage] else []) ++ c.flags.filterMap objection).eraseDups

def reasons (c : Argv.Command) : List Reason :=
  (messages c).map fun text => (text,none)

def eligible (c : Argv.Command) := !c.testing && c.flags.all covered

-- At startup the reason list is empty. These configuration reasons are
-- inserted first. The later work may add more, including source sites.
def agrees (c : Argv.Command) (a : Analysis) :=
  (!a.preflight || eligible c) && (reasons c).isPrefixOf a.reasons

theorem allowed {c a} (ok : agrees c a) (ready : a.preflight) :
    ¬c.testing ∧ ∀ f ∈ c.flags, covered f := by
  unfold agrees at ok
  rw [Bool.and_eq_true] at ok
  simpa [ready,eligible,List.all_eq_true] using ok.1

theorem first {c a} (ok : agrees c a) : reasons c <+: a.reasons := by
  unfold agrees at ok
  rw [Bool.and_eq_true] at ok
  exact List.isPrefixOf_iff_prefix.mp ok.2

theorem gap {c a f} (ok : agrees c a) (mem : f ∈ c.flags) (no : ¬covered f) :
    a.preflight = false := by
  cases pre : a.preflight with
  | false => rfl
  | true => exact (no ((allowed ok pre).2 f mem)).elim

theorem recorded {c a text} (ok : agrees c a) (message : text ∈ messages c) :
    (text,none) ∈ a.reasons :=
  (first ok).subset (List.mem_map.mpr ⟨text,message,rfl⟩)

end Production.Vetting.Configuration
