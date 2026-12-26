import P3ValueHash
import P3FlowChecks

namespace Production.Standard.ValueHash
open PartC Flow
set_option autoImplicit false

def event (line : Site × String) : Effect := .io "stdout" (ThorFrontResolve.spelling line.2)

def stepLine : Lines → Instruction Lines
  | [] => .stop (.returned [])
  | line::rest => .advance line.1 (some (event line)) rest

def machine (lines : Lines) : Machine where
  Control := Lines
  pointerBytes := 8
  positive := by decide
  start
    | .start .. => some lines
    | _ => none
  next lines _ := stepLine lines

def run (lines : Lines) : Runtime :=
  ⟨machine lines,⟨["main"],[],[("main","proc",[],[])],[]⟩,fun _ _ => True⟩

def read : Extension.Reader :=
  fun p i => (recognize p i).map fun lines => .accept (run lines)

-- No input pointer is exposed in this fragment. Consuming these
-- immutable literal bytes has no memory effects at any observation.
theorem allLines (lines rest : Lines) (h : Heap) :
    finish (m := machine lines) (rest.length + 1) (h,rest) =
      some (⟨rest.map event,.returned [],h.shared⟩ : Answer) := by
  induction rest with
  | nil => rfl
  | cons line rest ih =>
    change (finish (m := machine lines) (rest.length+1) (h,rest)).map
      (fun endState => {endState with output := [event line] ++ endState.output}) = _
    rw [ih]
    rfl

def start (lines : Lines) (stdin : ThorInput.Bytes) : Config (machine lines) :=
  (⟨{Literal.initial with external := stdin},1⟩,lines)

theorem noBadAccess (lines : Lines) : Vetting.Safe (runtime (run lines) []).memory := by
  apply invariant (m := machine lines) (fun _ _ => rfl)
  · exact ⟨start lines [],[],[],emptyInput,rfl⟩
  · rintro ⟨h,rest⟩ _
    exact ⟨_,_,allLines lines rest h⟩

theorem required (lines : Lines) (args : List String) (stdin : ThorInput.Bytes) :
    (runtime (run lines) []).must (Flow.initial args stdin)
      (.finite (lines.map event) (.returned []) (start lines stdin).1.shared) :=
  ⟨trivial,start lines stdin,rfl,observed (allLines lines lines (start lines stdin).1)⟩

end Production.Standard.ValueHash
