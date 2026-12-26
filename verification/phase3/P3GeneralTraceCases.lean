import P3GeneralTraceLocation
import P3GeneralHeaderLimits

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay Reporting
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 85000
set_option maxHeartbeats 160000000

-- Physical source has no failure. Only the current helper buffer
-- releases the value before use. Both files have a main-package declaration.
def entryPoint := "package main\nmain :: proc() { test() }\n"
def originalHelper := "package main\nimport \"core:fmt\"\ntest :: proc() { fmt.println(7) }\n"
def helperBody (binding message : String) := "package main\nimport \"core:fmt\"\ntest :: proc() {\n    s := f\"{7}\"\n    " ++ binding ++ "\n    delete(s)\n    fmt.println(\"" ++ message ++ "\"); fmt.println(a)\n}\n"
def editedHelper := helperBody "a := s" "π💡"
def originalRequest (act : ThorShipPlan.Action) :=
  ask [("main.thor",entryPoint),("test.thor",originalHelper)] act
def withEditorText (act : ThorShipPlan.Action) (text : String) : Input :=
  { originalRequest act with overlays := [⟨"/p","test.thor",ThorFrontResolve.spelling text⟩] }

def cite (cmd : ThorShipPlan.Action) (utf16 : Bool) :=
  current api requested host (withEditorText cmd editedHelper) 900 utf16

def selectedLine (pos : Site) : Option Span :=
  (Selection.sources host (input [("main.thor",editedHelper)] .build)).bind
    (fun docs => locate true docs pos)

theorem overlayRange :
    modes.all (fun act =>
      (cite act true).map Report.primary == some
        ⟨("/p/test.thor",116,130),(6,24),(6,38),"fmt.println(a)"⟩ &&
      (cite act false).map Report.primary == some
        ⟨("/p/test.thor",116,130),(6,27),(6,41),"fmt.println(a)"⟩) := by
  decide +kernel

theorem relatedUses :
    (cite .vet true).map (fun r => r.history.map Span.text) =
      some ["f\"{7}\"","s","s","a","delete(s)","delete(s)","fmt.println(\"π💡\")","a"] ∧
    (cite .vet true).map (fun r => r.history.map (·.site.2)) =
      some [(57,63),(52,53),(73,74),(68,69),(79,88),(79,88),(93,114),(128,129)] := by
  decide +kernel

-- The same bytes sent in an unsaved buffer, a changed buffer and an
-- identical file name on disk must never share a saved coordinate.
theorem snapshotCases :
    (current api requested host (withEditorText .vet (helperBody "a := s" "hi"))
          900 true).map Report.primary =
      some ⟨("/p/test.thor",112,126),(6,23),(6,37),"fmt.println(a)"⟩ ∧
    (current api requested host (originalRequest .vet) 900 true).isNone ∧
    (current api requested host (withEditorText .vet editedHelper) 0 true).isNone ∧
    (current api requested host (withEditorText .vet (helperBody "a :=" "π💡"))
        900 true).isNone ∧
    Compare.fresh [("main.thor",entryPoint),("test.thor",originalHelper)] =
      some (printed ["7"]) := by decide +kernel

theorem invalidSpans :
    [("/p/main.thor",106,107), ("/p/main.thor",107,108), ("/p/main.thor",109,111),
     ("/p/main.thor",111,112), ("/p/main.thor",111,109), ("/p/main.thor",116,116),
     ("/p/main.thor",128,1000), ("/p/test.thor",116,130)].all
      (fun p => (selectedLine p).isNone) ∧
    selectedLine ("/p/main.thor",106,112) =
      some ⟨("/p/main.thor",106,112),(6,17),(6,20),"π💡"⟩ := by decide +kernel

-- A citation may span lines, but every range in a trace must be
-- justified by a single active source. Never skip a bad earlier note.
def selectedDoc : Selection.Unit :=
  ⟨⟨"/p","main.thor",ThorFrontResolve.spelling editedHelper⟩,0,none⟩
def lastUse : Site := ("/p/main.thor",116,130)

theorem traceIntegrity :
    (describe true [selectedDoc] [lastUse]).isSome ∧
    (describe true [selectedDoc,selectedDoc] [lastUse]).isNone ∧
    (describe true [selectedDoc] [("/p/missing.thor",1,2),lastUse]).isNone ∧
    (describe true [selectedDoc] [("/p/main.thor",106,107),lastUse]).isNone ∧
    (describe true [selectedDoc] []).isNone ∧
    (describe true [selectedDoc] [lastUse,lastUse]).map (fun r => r.history.map Span.site) =
      some [lastUse] ∧
    (selectedLine ("/p/main.thor",79,114)).map (fun p => (p.left,p.right,p.text)) =
      some ((5,4),(6,22),"delete(s)\n    fmt.println(\"π💡\")") := by decide +kernel

-- Offsets count original bytes, including CRLF. The range rule can
-- already work on these documents independently of source elaboration.
theorem documentPositions :
    let bytes := ThorFrontResolve.spelling "x\r\nπ💡"
    Policy.position true bytes 3 = some (1,0) ∧
    Policy.position true bytes 9 = some (1,3) ∧
    Policy.position false bytes 9 = some (1,6) ∧
    (Policy.position true bytes 6).isNone ∧
    (Policy.position true bytes 10).isNone := by decide +kernel

end Production.Standard.General.Reference.Surface.Tests
