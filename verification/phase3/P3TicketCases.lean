import P3BlockTests
import P3Floor

/- Exercise the source reader, not hand-written runtime instructions.
   All cases have uniquely defined results with the original heap
   restored. An access through a stale guard traps *before* a read. -/
namespace Production.Standard.Tickets.Tests
open PartC Flow Blocks Blocks.Tests
open ThorFrontResolve (spelling)
set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 16000000

inductive Case where
  | owners | child | copies | delayed | expired | looped

def source : Case → String
  | .owners => include_str "fixtures/tickets/owners.thor"
  | .child => include_str "fixtures/tickets/child.thor"
  | .copies => include_str "fixtures/tickets/copies.thor"
  | .delayed => include_str "fixtures/tickets/defer.thor"
  | .looped => include_str "fixtures/tickets/loop.thor"
  | .expired => include_str "fixtures/tickets/expired.thor"

def events : Case → List Effect
  | .owners => [flagLine false,flagLine false,flagLine true,flagLine false,newline 42]
  | .child => [flagLine false,flagLine false]
  | .copies => [newline 5,newline 31]
  | .delayed => [flagLine true,flagLine false]
  | .looped => [newline 17]
  | .expired => []

def result (win : Bool) : Case → Stop
  | .expired => .trapped (Installation.Floor.root win,293,306) "shared.get needs a live read or write guard"
  | _ => .returned []

variable (win : Bool) (c : Case)
def body := read (Installation.Floor.root win) (spelling (source c))
def script := (body win c).getD ⟨("",0,0),[],[]⟩

theorem reads : body win c = some (script win c) := by
  have yes : (body win c).isSome := by cases c <;> cases win <;> decide +kernel
  unfold script
  cases h : body win c <;> simp_all

theorem valid : (script win c).errors = [] := by cases c <;> cases win <;> decide +kernel
theorem distinct : Reference.parse (spelling (source c)) = none := by cases c <;> decide +kernel

def answer (stdin : ThorInput.Bytes) : Flow.Answer :=
  ⟨events c,result win c,(initialHeap stdin).shared⟩

theorem restored (stdin) :
    finish 140 (startup (script win c) stdin) = some (answer win c stdin) := by
  have closed : finish 140 (startup (script win c) []) = some (answer win c []) := by
    cases c <;> cases win <;> decide +kernel
  change finish 140 (outside stdin (startup (script win c) [])) = _
  rw [changeInput,closed]
  rfl

theorem safe : Vetting.Safe (memory (machine (script win c))) := by
  apply invariant (fun _ _ => rfl)
  · exact ⟨startup (script win c) [],[],[],Flow.emptyInput,rfl⟩
  · rintro q ⟨args,stdin,_,hit⟩
    have eq : startup (script win c) stdin = q := Option.some.inj hit
    rw [← eq]
    exact ⟨_,_,restored win c stdin⟩

theorem onlyOutput {args stdin actual}
    (ran : (runtime (run (script win c)) []).may (initial args stdin) actual) :
    actual = .finite (events c) (result win c) (initialHeap stdin).shared := by
  obtain ⟨q,h,allowed⟩ := ran
  have eq : startup (script win c) stdin = q := Option.some.inj h
  subst q
  exact Flow.exclusive (fun _ _ => rfl) (restored win c stdin) allowed

end Production.Standard.Tickets.Tests
