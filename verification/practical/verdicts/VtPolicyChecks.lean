import VtDeliveryChecks

namespace Practical.Verdicts.PolicyChecks
open PartC Production Production.Standard Flow Vetting
set_option autoImplicit false

open Cases InputChecks DeliveryChecks Separation Advisory
set_option maxRecDepth 22000
set_option maxHeartbeats 3000000

def policies : Attributes.Policies :=
  [(site 1,{ignored := [.lifetimeUnknown,.unused,.leakUnknown]})]
def problem : Cause := ⟨"check","attr-ignore",site 1,[]⟩
def issues : List Attributes.Finding :=
  [.recommendation (site 1) .unused,.recommendation (site 2) .unused,
   .uncertain [site 1] false,.uncertain [site 1,site 2] true,
   .uncertain [] true,.confirmed (site 1),.mandatory problem]
-- scoped
#guard (Separation.visible policies issues).length == 5 &&
  !Attributes.quiet policies (.recommendation (site 2) .unused) &&
  !Attributes.quiet policies (.uncertain [site 1,site 2] true) &&
  !Attributes.quiet policies (.uncertain [] true) &&
  !Attributes.quiet policies (.confirmed (site 1)) &&
  !Attributes.quiet policies (.mandatory problem)

def edit (tag here : String) : Suggestions :=
  let prefixText := "package main\nmain :: proc() { " ++ tag
  let bytes := ThorFrontResolve.spelling
  let after := prefixText ++ here ++ "x := 3\n}\n"
  ⟨⟨"/p","main.thor",bytes (prefixText ++ "x := 3\n}\n"),bytes after⟩,
   [⟨prefixText.length,prefixText.length,bytes "@(unused) "⟩],true⟩
def add := edit "" "@(unused) "
-- protectedEdit
#guard (proposals add).length == 1 && (proposals {add with applyEdits := false}).isEmpty &&
  (proposals (edit "@(vet_ignore={.unused}) " "@(unused) ")).isEmpty &&
  (proposals (edit "@(vet_ignore={.pure}) " "@(unused) ")).length == 1 &&
  (proposals (edit "" "@(unused)   ")).isEmpty
-- mandatoryError
#guard ok.any fun p =>
  let d := deliver (trial p {}) counts policies issues add
  d.outcome.isNone && d.edits.isEmpty && d.diagnostics.length == 5
-- invalidPolicy
#guard ok.any fun p =>
  let ps : Attributes.Policies := [(site 1,{ignored := [.unused],problem := some problem})]
  let d := deliver (trial p {}) counts ps [] add
  d.outcome.isNone && d.edits.isEmpty && d.diagnostics.length == 1
-- compulsoryTrace
#guard ok.any fun p =>
  let run := trial p PathChecks.bad
  let d := deliver run counts policies (issues.take 6) add
  d.outcome == some (Report.render run counts,3) && d.edits.length == 1

def sample (xs : List Bool) (complete := true) : VetVerdict.Evidence :=
  ⟨fun i => i < 2,fun _ => false,fun i => if i == 0 then xs else [],fun _ => true,complete⟩
def findings : List Item :=
  [⟨.definite,some ⟨.owner,0,[]⟩⟩,⟨.possible,some ⟨.owner,0,[1]⟩⟩,
   ⟨.cleanupStop,some ⟨.budget,0,[1]⟩⟩]
-- missedRelease
#guard ok.any fun p =>
  let r := trial p {}
  remaining r (sample []) findings == [.definite,.possible] &&
  remaining r (sample [true,false,true]) findings == [.definite,.possible] &&
  remaining r (sample [true,true]) findings == [.definite] &&
  remaining r (sample [true] false) findings == [.definite,.cleanupStop]
-- coverage
#guard ok.any fun p =>
  let r := trial p {}
  let seen := sample [true]
  !dischargeAt r seen ⟨.owner,0,[1,2]⟩ && !dischargeAt r seen ⟨.owner,1,[0]⟩ &&
  !dischargeAt r seen ⟨.budget,1,[2]⟩ &&
  keep r seen ⟨.possible,some ⟨.budget,0,[1]⟩⟩ &&
  keep r seen ⟨.cleanupStop,some ⟨.owner,0,[1]⟩⟩ &&
  remaining (trial p {} 1) seen findings == [.definite,.possible,.cleanupStop] &&
  remaining (trial p PathChecks.bad) seen findings == [.definite,.possible,.cleanupStop]

end Practical.Verdicts.PolicyChecks
