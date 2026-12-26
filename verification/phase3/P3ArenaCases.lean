import P3ArenaProofs
import P3BlockTests
import P3Floor

namespace Production.Standard.Arena.Tests
open PartC Flow Blocks Blocks.Tests
open ThorFrontResolve (spelling)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 9000000

def nested := include_str "fixtures/arena/nested.thor"
def expired := include_str "fixtures/arena/expired.thor"
section
variable (win : Bool)
def path := Installation.Floor.root win
def script (text : String) :=
  (read (path win) (spelling text)).getD ⟨("",0,0),[],[]⟩
def good := script win nested
def bad := script win expired

theorem matched {text} (yes : (read (path win) (spelling text)).isSome) :
    read (path win) (spelling text) = some (script win text) := by
  unfold script
  cases h : read (path win) (spelling text) <;> simp_all

theorem nestedRead : read (path win) (spelling nested) = some (good win) := by
  apply matched
  cases win <;> decide +kernel
theorem expiredRead : read (path win) (spelling expired) = some (bad win) := by
  apply matched
  cases win <;> decide +kernel

theorem valid : (good win).errors = [] ∧ (bad win).errors = [] := by cases win <;> decide +kernel

-- Three loop generations, one outer view and a return across two
-- active regions. The exact final shared heap equals the initial heap.
theorem restored (stdin) : finish 160 (startup (good win) stdin) = some (expected stdin) := by
  have closed : finish 160 (startup (good win) []) = some (expected []) := by cases win <;> decide +kernel
  change finish 160 (outside stdin (startup (good win) [])) = _
  rw [changeInput,closed]
  rfl

theorem noBadAccess : Vetting.Safe (memory (machine (good win))) := by
  apply invariant (fun _ _ => rfl)
  · exact ⟨startup (good win) [],[],[],Flow.emptyInput,rfl⟩
  · rintro q ⟨args,stdin,_,hit⟩
    have eq : startup (good win) stdin = q := Option.some.inj hit
    rw [← eq]
    exact ⟨_,_,restored win stdin⟩

theorem onlyOutput {args stdin actual}
    (ran : (runtime (run (good win)) []).may (initial args stdin) actual) :
    actual = .finite [.io "stdout" [49,48,10]] (.returned []) (initialHeap stdin).shared := by
  obtain ⟨q,h,allowed⟩ := ran
  have eq : startup (good win) stdin = q := Option.some.inj h
  subst q
  exact Flow.exclusive (fun _ _ => rfl) (restored win stdin) allowed

def badTrace : List Site :=
  [(path win,59,299),(path win,92,112),(path win,122,136),(path win,117,118),
   (path win,141,142),(path win,155,164),(path win,193,213),(path win,227,241),
   (path win,222,223),(path win,250,251),(path win,193,213),(path win,193,213),(path win,274,278)]

theorem dangling : Vetting.Failure (memory (machine (bad win))) (badTrace win) := by
  have expiredView : violation 42 (startup (bad win) []) [] = some (badTrace win) := by cases win <;> decide +kernel
  exact failed (.start ⟨[],[],Flow.emptyInput,rfl⟩) expiredView

theorem cannotValidate : ¬Vetting.Safe (memory (machine (bad win))) :=
  fun safe => Vetting.incompatible safe (dangling win)

end

def installLine := "context.allocator = basic.scoped_arena()\n"
def block (text : String) := read file (spelling (text ++ "fmt.println(2)\n}\n"))

example : (block (header ++ installLine)).isNone := by decide +kernel
example : (block arenaHeader).isNone := by decide +kernel
example : (block (arenaHeader ++ "basic.scoped_arena()\n")).isNone := by decide +kernel
example : (block (arenaHeader ++ installLine ++ "x := make([]int, 1)\ndelete(x)\n")).isNone :=
  by decide +kernel
example : (block (arenaHeader ++ installLine ++ "x := make([]int, 1)\ndefer delete(x)\n")).isNone :=
  by decide +kernel
example : (block (arenaHeader ++ installLine ++ "x := make([]int, 1)\nx = x[:]\n")).isNone :=
  by decide +kernel

-- Two installations at one depth still destroy the inner blocks
-- first. Its management allocation survives until the parent drains.
example (p q m n a b) :
    Drains 1 (retain (install (retain (install [] p 1 m) a) q 1 n) b) [b,n,a,m] [] :=
  root (rs := retain (install (retain (install [] p 1 m) a) q 1 n) b)
    (retained (installed (retained (installed (rs := []) trivial (by decide) _ _).1 _)
      (by decide) _ _).1 _)

end Production.Standard.Arena.Tests
