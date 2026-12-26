import P3AccessProofs
import P3CalibrationCases
import P3PackageCases

namespace Production.Standard.Packages.Permissions
open PartC Flow
open RequestTests (host)
open Reviewed.Tests (ask)
open Calls.Tests (supports)
open Blocks.Tests (initialHeap)
open Calibration (trial refusal visit)
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 45000000

open Tests (substitute)

def raw := include_str "fixtures/permissions/main.thor"
def out := [Blocks.newline 3]

theorem ok : trial raw 40 500 = some out := by decide +kernel

variable {t : Tools} {more : Source} {a : Attempt}

theorem built (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (ready : supports t raw .build) (args stdin) :
    ∃ y s image, Client.Exit t.processor a (ask raw .build) (.done y) s 0 ∧ s.published = [image] ∧
      ∀ o, t.processor.execute a.platform image (initial args stdin) o ↔
        o = .finite out (.returned []) (initialHeap stdin).shared :=
  Calibration.built ok correct platform fair ready args stdin

theorem ran (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (ready : supports t raw .run) :
    ∃ y s child, Client.Exit t.processor a (ask raw .run) (.done y) s 0 ∧ s.children = [child] ∧
      ∀ o, t.processor.execute a.platform child.image (initial [] []) o ↔
        o = .finite out (.returned []) Literal.initial :=
  Calibration.ran ok correct platform fair ready

theorem vetted (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (ready : supports t raw .vet) :
    ∃ y s report, Client.Exit t.processor a (ask raw .vet) (.done y) s 0 ∧
      s.reports = [report] ∧ report.verdict ≠ .unsafeCode :=
  Calibration.vetted ok correct platform fair ready


-- Changing just the actual arguments changes the permission obligation.
-- The invalid program must fail before any independent backend check.
def active := substitute raw "proxy(a, b)" "proxy(b, a)"
def site : Cause := ⟨"check","binding-slice",("/p/main.thor",256,257),
  [("/p/main.thor",197,198),("/p/main.thor",166,171),("/p/main.thor",83,89)]⟩
theorem invalid : refusal active 40 = some site := by decide +kernel

theorem blocked {act} (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (member : act ∈ [.build,.run,.vet]) (ready : supports t active act) :
    ∃ ds : List Notice, ∃ log n, ds.map cause = [site] ∧ OriginalReport (ask active act) ds ∧
      Client.Exit t.processor a (ask active act) (.refused ds) log n ∧ Client.Refused log n :=
  Calibration.blocked invalid correct platform fair member ready

def delayed (view : Bool) :=
  substitute active "proxy(b, a)" (if view then "proxy(b, #runtime(a[:]))" else "proxy(b, #runtime(a))")

def delayedCause (view : Bool) :=
  {site with location := ("/p/main.thor",256,if view then 270 else 267)}

theorem delayedInvalid (view : Bool) :
    refusal (delayed view) 40 = some (delayedCause view) := by
  cases view <;> decide +kernel

-- The tests observe native exit codes. Linking that observation to the
-- machine below still needs a faithful production interpretation.
theorem incompatible {act view answer log}
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (member : act ∈ [.build,.run,.vet]) (ready : supports t (delayed view) act)
    (successful : Client.Exit t.processor a (ask (delayed view) act) answer log 0) :
    ¬ Correct (Reviewed.standard t.equipment more) t := by
  intro correct
  obtain ⟨_,_,_,_,_,exit,refused⟩ :=
    Calibration.blocked (delayedInvalid view) correct platform fair member ready
  exact refused.1 (Client.unique exit successful).2.1

end Production.Standard.Packages.Permissions
