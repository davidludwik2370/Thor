import HReturnChecks
import HRoute

namespace Practical.Hardening.BranchChecks
open Practical.Hardening Practical.Hardening.Control Practical.Hardening.Controls
set_option autoImplicit false

def p := Guard.input 0 true
def q := Guard.input 1 true
def nop := Code.jump .next

-- A single trip through a loop with a post followed by a false loop
-- condition. The two exits distinguish skipping the post from executing it.
def once (body : Code) (post : Code := nop) : Code :=
  .label 9 (.loop 7 (.block body) (.seq post (.jump (.leave 9))))

def leaf (n arm : Nat) : Code :=
  let fault := n / 48
  let keep := 4 + (arm + n/12)%2
  let release (slot : Nat) : Code :=
    if n/24%2 = 1 then .later (.drop slot) else .act (.use (.drop slot))
  let out := 6 + arm
  let finish := Code.jump (.ret [some out])
  let last := if fault = 4 + arm then .seq (release keep) finish else finish
  let clean := if fault = 1 + arm then last else .seq (release (9 - keep)) last
  .seq (.act (.use (.copy out keep))) clean

def alternatives (n : Nat) : Code :=
  let a := Code.block (leaf n 0)
  let b := Code.block (leaf n 1)
  let c := leaf n 2
  let first := Code.seq (.choose p a nop) (.seq (.choose q b nop) c)
  let extra := Code.jump (.ret [some 4])
  let trip := fun how => Code.seq (once (.seq (.choose p a nop) (.seq (.choose q (.jump how) nop) b))) c
  match n%12 with
  | 0 => .seq (.choose p (.choose q a nop) b) c
  | 1 => first
  | 2 => .choose p a (.choose q b c)
  | 3 =>
    let second := Code.block (.seq (.choose p a nop) b)
    .choose p (.arm (.block (.jump .fall)) second) (.choose q second c)
  | 4 => .choose p (.choose (.input 0 false) extra a) (.choose q b c)
  | 5 => .seq (.choose (.fixed false) extra nop) first
  | 6 => .seq (.label 8 (.choose p (.block (.choose q a (.jump (.leave 8)))) b)) c
  | 7 => .seq (.choose p (.choose q a nop) nop) (.choose (.input 0 false) b c)
  | 8 =>
    let yes := Code.block (.seq (.choose q a nop) b)
    .choose (.input 0 false) yes (.choose q yes c)
  | 9 => trip (.leave 7)
  | 10 => trip (.again 7)
  | _ => first

def program (n : Nat) : Code :=
  .seq (.act (.create 4)) (.seq (.act (.create 5)) (alternatives n))

def check (body : Code) (fuel : Nat := 64) : Bool :=
  let call : Route.Call := ⟨initial, [], .literal (some 0), [true],
    fun k => if k = 0 then some ⟨body,[.drop 0],[]⟩ else none⟩
  Cache.siteOK (Linked.site (Route.lower call fuel))

def sample (body : Code) (input : Nat) : String × String :=
  let fs : Explore.Facts := fun k => some (input.testBit (1-k))
  match Explore.survey 64 (beginAt body) fs with
  | [(some (.normal ops _ [some dst]),_)] =>
    (toString (dst-6),toString ((Execution.run initial ops).slot dst))
  | _ => ("?","?")

def row (n : Nat) : String :=
  let body := program n
  let results := (List.range 4).map (sample body)
  s!"{String.join (results.map Prod.fst)} {String.join (results.map Prod.snd)} {(check body).toNat}"

def good := Code.seq (.act (.create 4)) (.jump (.ret [some 4]))
def loopForever := Code.loop 7 nop nop
def invalidRead := Code.seq (.act (.create 4))
  (.seq (.act (.use (.drop 4))) (.act (.use (.inspect 4))))
def halt := Code.jump .stop

theorem incompleteSibling : check (.choose p good loopForever) 12 = false := by decide +kernel
theorem invalidSibling : check (.choose p good (.jump .fall)) = false := by decide +kernel
theorem unreachableSibling : check (.choose p good (.choose p loopForever good)) = true :=
  by decide +kernel
theorem dynamicSibling : check (.choose .dynamic good (.choose .dynamic (.jump .fall) good)) = false :=
  by decide +kernel
theorem abrupt : check (.choose q good (.seq (.later (.drop 1)) (.seq halt invalidRead))) = true :=
  by decide +kernel
theorem abruptPrefix : check (.choose q good (.seq invalidRead halt)) = false := by decide +kernel
theorem noReturnSuffix : check (.seq good invalidRead) = true := by decide +kernel
theorem skipPost : check (.seq (once (.jump (.leave 7)) invalidRead) good) = true := by decide +kernel
theorem takePost : check (.seq (once (.jump (.again 7)) invalidRead) good) = false := by decide +kernel

def ordered (first second : Storage.Action) (exit : Signal) : Code :=
  .seq (.act (.create 5)) (.seq (.later first) (.block (.seq (.later second) (.jump exit))))

theorem unwindBreak : check (.seq (once (ordered (.drop 5) (.inspect 5) (.leave 7))) good) = true :=
  by decide +kernel
theorem unwindContinue : check (.seq (once (ordered (.inspect 5) (.drop 5) (.again 7))) good) = false :=
  by decide +kernel
theorem unwindFall : check (.arm (.block (ordered (.inspect 5) (.drop 5) .fall)) good) = false :=
  by decide +kernel
theorem unwindReturn : check (.seq (.act (.create 4))
    (ordered (.drop 5) (.inspect 5) (.ret [some 4]))) = true := by decide +kernel
theorem unwindOrdinary : check (.seq (.block (ordered (.drop 5) (.inspect 5) .next)) good) = true :=
  by decide +kernel
theorem nestedOuter : check (.seq (once (.loop 8 (.jump (.leave 7)) invalidRead) invalidRead) good) = true :=
  by decide +kernel

end Practical.Hardening.BranchChecks
