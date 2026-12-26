import P3GeneralNoticeCases
import P3GeneralNoticeProofs
import P3GeneralFieldCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay Attributes
open RequestTests (host)
set_option autoImplicit false
set_option maxRecDepth 180000
set_option maxHeartbeats 450000000

-- A missing derivation is not a diagnostic. The corresponding compiler
-- tests require actual rejection and the original diagnostic span.
theorem noticeReferences :
    [fieldChange an_group "fmt.println(9)" "fmt.println(b)",
     fieldChange an_group "fmt.println(9)" "a=7",
     fieldChange an_group "fmt.println(9)" "_ = &b",
     fieldChange an_group "fmt.println(9)" "_ = a",
     fieldChange an_group "fmt.println(9)" "other:=a; fmt.println(other)",
     fieldChange an_group "fmt.println(9)" "fmt.println(f\"{a}\")",
     fieldChange an_group "fmt.println(9)" "_ = type_of(b)",
     fieldChange an_group "fmt.println(9)" "_ = size_of(a)",
     fieldChange an_group "fmt.println(9)" "if false { fmt.println(b) }",
     fieldChange an_group "fmt.println(9)" "defer fmt.println(a)"].all
      (fun fs => (openMain fs).isNone) := by decide +kernel

theorem noticeInScope :
    [fieldChange an_group "fmt.println(9)" "when true { fmt.println(a) }",
     fieldChange an_shadow "x:=2" "x:=x+2",
     fieldChange an_shadow "fmt.println(3)" "fmt.println(x)",
     fieldChange an_stage "when false" "if false",
     fieldChange an_select "when true" "when false",
     fieldChange an_guarded "return 8" "return vacant()",
     fieldChange an_guarded "\"vacant\"" "vacant()",
     fieldChange an_constlocal "@(unused)" "fmt.println(quirk); @(unused)",
     fieldChange an_localproc "fmt.println(2)" "fmt.println(helper())",
     fieldChange an_joined "driver:=1" "driver:=1; _=driver"].all
      (fun fs => (openMain fs).isNone) := by decide +kernel

theorem noticePlacement :
    [fieldChange an_group "a,b:=" "_,_:=",
     fieldChange an_group "unused,vet" "unused,unused,vet",
     fieldChange an_group "unused,vet" "unused=true,vet",
     fieldChange an_group "@(unused," "@(unused) @(unused,",
     fieldChange an_group "a,b:=1,2" "fmt.println(4)",
     fieldChange an_stage "@(unused)" "@(unused);",
     fieldChange an_advice ".unused,.immutable" ".unused,.leak",
     fieldChange an_advice ".unused,.immutable" "",
     fieldChange an_advice "@(vet_ignore" "@(vet_ignore={.pure}) @(vet_ignore"].all
      (fun fs => (openMain fs).isNone) := by decide +kernel

theorem noticeUnmuted :
    [fieldChange an_advice "seen:=7" "seen:=unknown_input",
     fieldChange an_advice "seen:=7" "seen:>7;seen=10",
     fieldChange an_advice "seen:=7" "seen:=7;seen:=10",
     fieldChange an_advice "main ::" "@(unused) main ::",
     fieldChange an_flag "vet_ignore={.unused}" "unused",
     fieldChange an_group "fmt.println(9)" "fmt.println(b);fmt.println(a)",
     fieldChange an_joined "@(vet_ignore={.unused})" "@(no_alloc)",
     fieldChange an_watched "x:=1" "x:=1;_=x+false"].all
      (fun fs => (openMain fs).isNone) := by decide +kernel


def noticeMap (fs : Files) (a : ThorShipPlan.Action) :=
  sourcePolicies host (input fs a)

def noticeAt (n size : Nat) : Site := ("/p/main.thor",n,n+size)

-- Adjacent grouped names at two source positions, advisory-only
-- and mandatory behavior on the same declaration, and a neighboring
-- untagged local. Test the actual file selection for all three commands.
def adviceAt (a : ThorShipPlan.Action) : Bool := Id.run do
  let some ps := noticeMap an_watched a | return false
  let some qs := noticeMap an_muted a | return false
  let some rs := noticeMap an_group a | return false
  let some ts := noticeMap an_flag a | return false
  let some fs := noticeMap an_both a | return false
  let x := noticeAt 80 1
  let y := noticeAt 89 1
  let first := noticeAt 95 1
  let second := noticeAt 97 1
  let target := noticeAt 86 4
  return quiet ps (.recommendation x .immutable) &&
    !quiet ps (.recommendation y .immutable) && !quiet ps (.recommendation x .unused) &&
    quiet qs (.recommendation target .pure) && quiet qs (.recommendation target .unused) &&
    (qs.lookup target).any (fun q => q.unused.isNone && q.ignored.length == 2) &&
    rs.map Prod.fst == [first,second] &&
    [first,second].all (fun b => quiet rs (.recommendation b .immutable) &&
      quiet rs (.recommendation b .unused) && !quiet rs (.confirmed b) &&
      (rs.lookup b).any (·.unused.isSome)) &&
    quiet ts (.recommendation (noticeAt 37 6) .unused) &&
    (fs.lookup (noticeAt 61 4)).any (fun f => f.free.isSome && f.muted .pure)

theorem noticeSites : modes.all adviceAt := by decide +kernel

def checkRef (a : ThorShipPlan.Action) : Bool := Id.run do
  let some tags := noticeMap an_group a | return false
  let ptr := noticeAt 97 1
  let occurrence := noticeAt 120 1
  let kinds : List General.Policy.Use := [.write,.alias,.address,.capture,.typeQuery,.discard,.read]
  return kinds.all (fun kind =>
    (General.Policy.forbidden tags ⟨ptr,occurrence,kind⟩).any fun e =>
      e.location == occurrence && e.related == [ptr] && !quiet tags (.mandatory e)) &&
    (General.Policy.forbidden tags ⟨ptr,occurrence,.attribute⟩).isNone &&
    (General.Policy.forbidden tags ⟨noticeAt 42 1,occurrence,.read⟩).isNone

theorem noticeDuties : modes.all checkRef := by decide +kernel

def noticePair (call : String) : Files :=
  [("main.thor","package main\nmain :: proc() {}\n" ++ call),
   ("helper.thor","package main\n@(unused) pending :: proc() {}\n")]

theorem noticePackage :
    (openMain (noticePair "")).isSome ∧
    (noticeMap (noticePair "other :: proc() { pending() }\n") .vet).isNone ∧
    (openMain (noticePair "other :: proc() { pending() }\n").reverse).isNone := by
  decide +kernel

end Production.Standard.General.Reference.Surface.Tests
