import P3GraphMemory
import P3BlockTests
import P3Floor

namespace Production.Standard.Graph.Tests
open PartC Flow Blocks Blocks.Tests
open ThorFrontResolve (spelling)
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 11000000

def cycle := include_str "fixtures/graph/cycle.thor"
def expired := include_str "fixtures/graph/expired.thor"

section
variable (win : Bool)
def filename := Installation.Floor.root win
def script (text : String) :=
  (read (filename win) (spelling text)).getD ⟨("",0,0),[],[]⟩
def good := script win cycle
def bad := script win expired

theorem matched {text} (yes : (read (filename win) (spelling text)).isSome) :
    read (filename win) (spelling text) = some (script win text) := by
  unfold script
  cases h : read (filename win) (spelling text) <;> simp_all

theorem cycleRead : read (filename win) (spelling cycle) = some (good win) := by
  apply matched
  cases win <;> decide +kernel
theorem expiredRead : read (filename win) (spelling expired) = some (bad win) := by
  apply matched
  cases win <;> decide +kernel

theorem valid : (good win).errors = [] ∧ (bad win).errors = [] := by cases win <;> decide +kernel

-- Modifying one of the cloned edges is visible through its twin.
-- The back edge points at the new root. A shallow record assignment
-- still reaches the source. Neither clone write changes the source.
def output : List Effect := [.io "stdout" [49,50,10],.io "stdout" [55,10],
    .io "stdout" [53,10],.io "stdout" [51,10]]
def answer (stdin : ThorInput.Bytes) : Answer := ⟨output,.returned [],(initialHeap stdin).shared⟩

theorem restored (stdin) : finish 128 (startup (good win) stdin) = some (answer stdin) := by
  have closed : finish 128 (startup (good win) []) = some (answer []) := by cases win <;> decide +kernel
  change finish 128 (outside stdin (startup (good win) [])) = _
  rw [changeInput,closed]
  rfl

theorem safe : Vetting.Safe (memory (machine (good win))) := by
  apply invariant (fun _ _ => rfl)
  · exact ⟨startup (good win) [],[],[],Flow.emptyInput,rfl⟩
  · rintro q ⟨args,stdin,_,hit⟩
    have eq : startup (good win) stdin = q := Option.some.inj hit
    rw [← eq]
    exact ⟨_,_,restored win stdin⟩

theorem onlyOutput {args stdin actual}
    (ran : (runtime (run (good win)) []).may (initial args stdin) actual) :
    actual = .finite output (.returned []) (initialHeap stdin).shared := by
  obtain ⟨q,h,allowed⟩ := ran
  have eq : startup (good win) stdin = q := Option.some.inj h
  subst q
  exact Flow.exclusive (fun _ _ => rfl) (restored win stdin) allowed

def badTrace : List Site :=
  [(filename win,100,333),(filename win,113,114),(filename win,136,142)] ++
  List.replicate 4 (filename win,160,179) ++ List.replicate 2 (filename win,226,232) ++
  List.replicate 3 (filename win,242,259) ++ [(filename win,305,312)]

theorem dangling : Vetting.Failure (memory (machine (bad win))) (badTrace win) := by
  have retired : violation 42 (startup (bad win) []) [] = some (badTrace win) := by cases win <;> decide +kernel
  exact failed (.start ⟨[],[],Flow.emptyInput,rfl⟩) retired

theorem cannotValidate : ¬Vetting.Safe (memory (machine (bad win))) :=
  fun ok => Vetting.incompatible ok (dangling win)

end

def prefixText := graphPrefix ++ "Tree :: struct {value: int, next: ^Tree}\nmain :: proc() {\na := Tree{value=1}\n"
def closing := "fmt.println(2)\n}\n"
def cloneCall := "c, e := basic.deepclone(&a)\n"
def guardLine := "if e != .None { panic(\"clone\") }\n"
def accept (body : String) := (read file (spelling (prefixText ++ body ++ closing))).isSome

-- The source has a nil edge, not a cycle. Neither operation creates
-- storage for the absent target. The stack entry still expires.
def nilCase := prefixText ++ "b := a.next\nc, e := basic.deepclone(b)\n" ++ guardLine ++
  "f := basic.deepfree(c)\nif f != .None { panic(\"free\") }\n" ++ closing

theorem nilRoundTrip : (read file (spelling nilCase)).isSome ∧
    finish 32 (startup (exampleScript nilCase) []) =
    some ⟨[.io "stdout" [50,10]],.returned [],(initialHeap []).shared⟩ := by decide +kernel

-- Errors outside the grammar go to the remaining source interpreter.
example : accept (cloneCall ++ guardLine) := by decide +kernel
example : !accept cloneCall := by decide +kernel
example : !accept (cloneCall ++ "if f != .None { panic(\"clone\") }\n") := by decide +kernel
example : !accept (cloneCall ++ guardLine ++ "g := c.left\n") := by decide +kernel
example : !accept (cloneCall ++ guardLine ++ "d := basic.deepfree(a)\nif d != .None { panic(\"free\") }\n") := by
  decide +kernel
example : !accept ("a.next = &b\n" ++ cloneCall ++ guardLine) := by decide +kernel
example : !accept (cloneCall ++ guardLine ++ "i := e + 1\n") := by decide +kernel
example : !accept ("c, c := basic.deepclone(&a)\n" ++ guardLine) := by decide +kernel
example : !accept (cloneCall ++ guardLine ++ "a.next = &c\n") := by decide +kernel
example : (schema (spelling (graphPrefix ++ "Cell :: struct {value: int, next, next: ^Cell" ++ graphPost))).isNone := by
  decide +kernel
example : (schema (spelling (graphPrefix ++ "Cell :: struct {value: int, next: ^Node" ++ graphPost))).isNone := by
  decide +kernel

end Production.Standard.Graph.Tests
