import P3AttrProofs
import P3EditCases

namespace Production.Standard.Editing
open PartC Native Corrections
set_option autoImplicit false

-- The same script must explain the physical writes and work in every
-- configuration. A policy cannot be recomputed on the edited file.
theorem honorsDirectives {book : Book} {t : Tools} {a : Attempt} {x : Input} {c : Argv.Command}
    (ok : Correct book t) (request : ApplyAt book a x c) :
    ∃ ws plan, Applied t a x ws plan ∧ Across book x c ws plan ∧
      ∀ w ∈ ws, ∀ changes, plan.lookup (address w) = some changes →
      ∀ ts ps, ThorFrontLex.scan w.prior 0 = some ts → zones w.prior ts = some ps →
      ∀ e ∈ changes, ∀ z ∈ ps, Protected.permitsEdit z w.prior e = true := by
  obtain ⟨ws,plan,done,all⟩ := oneScript ok request
  refine ⟨ws,plan,done,all,?_⟩
  intro w member changes selected ts ps scanned parsed e change z guard
  obtain ⟨es,found,replayed⟩ := done.bytes.2 w member
  have eq := Option.some.inj (selected.symm.trans found)
  subst es
  exact replayHonors replayed scanned parsed change guard

end Production.Standard.Editing

namespace Production.Corrections.Tests
set_option autoImplicit false
set_option maxRecDepth 30000

example : edit "@(vet_ignore={.unused}) n := 1"
    "@(unused) @(vet_ignore={.unused}) n := 1" 0 0 "@(unused) " = false := by decide +kernel
example : edit "@(vet_ignore={.unused}) n := 1"
    "@(vet_ignore={.unused}) @(unused) n := 1" 24 24 "@(unused) " = false := by decide +kernel
example : edit "@(vet_ignore={.unused}) import \"core:math\""
    "@(vet_ignore={.unused}) " 24 42 "" = false := by decide +kernel
example : edit "@(vet_ignore={.unused}) n := 1"
    "@(vet_ignore={.unused}) n :> 1" 27 28 ">" = true := by decide +kernel
example : edit "@(vet_ignore={.immutable}) n := 1"
    "@(vet_ignore={.immutable}) n :> 1" 30 31 ">" = false := by decide +kernel
example : edit "@(vet_ignore={.immutable}) n := 1"
    "@(unused) @(vet_ignore={.immutable}) n := 1" 0 0 "@(unused) " = true := by decide +kernel
example : edit "@(vet_ignore={.fn})\ntwice :: proc() {}"
    "@(vet_ignore={.fn})\ntwice :: fn() {}" 29 33 "fn" = false := by decide +kernel
-- The legacy String.splitOn path is an executable comparison.
#guard !(edit "@(vet_ignore=\"unused, pure\") twice :: proc() {}"
    "@(vet_ignore=\"unused, pure\") twice :: fn() {}" 38 42 "fn")
example : edit "@static @(vet_ignore={.fn, .fn,}) twice :: proc() {}"
    "@static @(vet_ignore={.fn, .fn,}) twice :: fn() {}" 43 47 "fn" = false := by decide +kernel
example : edit "@(vet_ignore={.semicolon}) n := 1;"
    "@(vet_ignore={.semicolon}) n := 1" 33 34 "" = false := by decide +kernel
example : edit "@(vet_ignore={.semicolon}) f :: proc() { n := 1; }"
    "@(vet_ignore={.semicolon}) f :: proc() { n := 1 }" 47 48 "" = true := by decide +kernel
example : edit "@(vet_ignore={.immutable}) f :: proc() { n := 1 }"
    "@(vet_ignore={.immutable}) f :: proc() { n :> 1 }" 44 45 ">" = true := by decide +kernel
example : edit "@(vet_ignore={.immutable}) x := 9\ny := 2"
    "@(vet_ignore={.immutable}) x := 9\ny :> 2" 37 38 ">" = true := by decide +kernel
example : edit "@(vet_ignore={.immutable}) x := 9\ny := 2"
    "@(vet_ignore={.immutable}) x :> 9\ny := 2" 30 31 ">" = false := by decide +kernel
example : edit "@(vet_ignore={.unused}) a := 2\nb := 3"
    "@(vet_ignore={.unused}) a := 2\n@(unused) b := 3" 31 31 "@(unused) " = true := by decide +kernel
example : edit "@(unused) x := 1"
    "@(unused) @(unused) x := 1" 0 0 "@(unused) " = false := by decide +kernel
example : edit "// @(vet_ignore={.immutable})\nx := 9"
    "// @(vet_ignore={.immutable})\nx :> 9" 33 34 ">" = true := by decide +kernel

end Production.Corrections.Tests
