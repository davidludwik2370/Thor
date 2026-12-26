import P3GeneralTyped
import P3GeneralLinkCases

namespace Production.Standard.General.Resolved.Core.Tests
open PartC Control Formation
set_option autoImplicit false
set_option maxHeartbeats 50000000
set_option maxRecDepth 50000

def runExpr (body : Expr) : Decl := {front with body := body}
def active (body : Expr) := formed [[runExpr body],[total]] entryKey

def flag (v : Bool) : Expr := .literal (.data (.flag v))
def callThrough (vs : List Expr) : Expr :=
  .callback (site 4) false (.literal (.callback (some totalKey))) vs

theorem arguments :
    formed files entryKey ∧
    active (display (callThrough [lit 2])) ∧
    ¬active (display (callThrough [flag false])) ∧
    ¬active (display (callThrough [])) ∧
    ¬active (display (invoke (flag true))) ∧
    ¬active (display (.direct (site 2) totalKey [lit 2,lit 3])) ∧
    ¬active (display (.conditional (flag true) (lit 1) (flag false))) ∧
    ¬active (.conditional (flag false) (.ret (site 3) [lit 3]) (.list [])) ∧
    ¬active (.ensure (.list []) (.ret (site 2) [])) ∧
    ¬active (.again (site 9) (site 5)) ∧
    active (.thenDo (.ret (site 2) []) (display (flag true))) ∧
    ¬active (.thenDo (.ret (site 2) []) (display (.list []))) ∧
    ¬active (.thenDo (.ret (site 2) []) (display (invoke (flag true)))) := by
  decide +kernel

def localKey : Callee := (site 70,[])
def addr : Expr := .name localKey
def get : Expr := .primitive (site 71) .load [addr]
def put (val : Expr) : Expr := .assign (site 72) [addr] [val]
def localStorage (x rest : Expr) : Expr :=
  .local [localKey] (.primitive (site 70) (.localCell .int) [x])
    (.ensure rest (.primitive (site 73) .release [addr]))

def choice (yes : Bool) : Expr :=
  .select (site 80)
    [(none,lit 7),(some (flag yes),callThrough [get]),
      (some (flag false),lit 9)] (lit 8)
def demo (yes : Bool) : Expr :=
  localStorage (lit 1) (.thenDo (put (op .add get (lit 2))) (display (choice yes)))

def runBody (e : Expr) := witness [[runExpr e],[total]] 480
def expected (xs : List (BitVec 64)) : Flow.Answer :=
  ⟨xs.map Blocks.newline,.returned [],Literal.initial⟩

theorem composed :
    active (demo true) ∧ active (demo false) ∧
    runBody (demo true) = some (expected [1,2,3,6]) ∧
    runBody (demo false) = some (expected [7]) ∧
    ¬active (put (lit 1)) ∧
    ¬active (localStorage (flag false) (display get)) ∧
    ¬active (localStorage (lit 0) (put (flag true))) ∧
    ¬active (localStorage (lit 0) (.assign (site 3) [addr,addr] [lit 1])) ∧
    ¬active (.thenDo (demo true) (display get)) ∧
    ¬active (.local [localKey,localKey] (.list [lit 1,lit 2]) (.list [])) := by
  decide +kernel

theorem switches :
    ¬active (display (.select (site 1) [(some (flag true),.fall (site 2) (site 1)),
      (none,lit 2)] (lit 0))) ∧
    active (.statementSwitch (site 1) [(some (flag true),.fall (site 2) (site 1)),
      (none,.leave (site 3) (site 1))]) ∧
    active (.statementSwitch (site 1) [(none,.fall (site 2) (site 1))]) ∧
    runBody (.thenDo (.statementSwitch (site 1)
      [(none,.thenDo (display (lit 11)) (.fall (site 2) (site 1)))])
      (display (lit 22))) = some (expected [11,22]) ∧
    ¬active (.statementSwitch (site 1) [(none,.fall (site 2) (site 7))]) ∧
    ¬active (.statementSwitch (site 1) [(none,lit 2)]) ∧
    ¬active (display (.select (site 1) [(none,lit 1),(none,lit 2)] (lit 0))) ∧
    ¬active (display (.select (site 1) [(none,.fall (site 2) (site 1))] (lit 0))) ∧
    ¬active (display (.select (site 1) [(none,.leave (site 2) (site 1))] (lit 0))) ∧
    ¬active (display (.select (site 1) [(some (flag false),flag true)] (lit 0))) ∧
    ¬active (display (.select (site 1) [(some (lit 1),lit 2)] (lit 0))) := by
  decide +kernel

def withNamed (rhs : Expr) : Decl :=
  ⟨{total.head with outputs := [⟨.base .int,some ("answer",localKey.1)⟩]},localStorage (lit 0)
    (.ensure (.namedReturn (site 4) [addr] [rhs]) (.thenDo (put (lit 9)) (display get)))⟩
def namedFiles (rhs : Expr) : Files := [[runExpr (display (invoke (lit 2)))],[withNamed rhs]]

theorem namedSlots :
    formed (namedFiles arg) entryKey ∧
    witness (namedFiles arg) 160 = some (expected [9,2]) ∧
    witness (namedFiles arg) 160 ≠ some (expected [9,9]) ∧
    ¬formed (namedFiles (flag true)) entryKey := by decide +kernel

-- Merging a returning branch with an empty branch used to hide a
-- forbidden return. Conversely a terminating cleanup need not produce [].
theorem delayedExits :
    ¬active (.ensure (.list []) (.conditional (flag false) (.ret (site 1) []) (.list []))) ∧
    ¬active (.ensure (.list []) (.ensure (.ret (site 1) []) (.list []))) ∧
    ¬active (.ensure (.list []) (.loop (site 1) (flag false) (.ret (site 2) []) (.list []))) ∧
    ¬active (.ensure (.list []) (.statementSwitch (site 1) [(none,.ret (site 2) [])])) ∧
    ¬active (.ensure (.list []) (lit 1)) ∧
    active (.ensure (.ret (site 1) []) (.trapAt (site 2) "stop")) ∧
    active (.ensure (.ret (site 1) []) (display (invoke (lit 1)))) ∧
    active (.ensure (.list []) (.loop (site 1) (flag true) (.leave (site 2) (site 1)) (.list []))) := by
  decide +kernel

theorem delayedNamed :
    let escaped := localStorage (lit 0) (.ensure (.ret (site 4) [lit 2])
      (.conditional (flag true) (.list []) (.namedReturn (site 5) [addr] [lit 9])))
    ¬formed [[front],[{withNamed arg with body := escaped}]] entryKey := by
  decide +kernel

end Production.Standard.General.Resolved.Core.Tests

namespace Production.Standard.General.Resolved
open PartC Control
set_option autoImplicit false

-- Keep tests in their original arm positions. The default's body must
-- still participate in textual fallthrough even when its test is absent.
theorem armOrder {α op : Type} (o : Operations α op) (scope : Env α)
    (xs : List (Option (Tree α op) × Tree α op)) :
    (alternatives o scope xs).map Arm.test = xs.map (fun a => a.1.map (eval o scope)) ∧
    (alternatives o scope xs).map Arm.body = xs.map (fun a => eval o scope a.2) := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    rcases x with ⟨_|guarded,body⟩ <;> simp [alternatives,ih.1,ih.2]

theorem selectedArm {α op : Type} (o : Operations α op) (scope : Env α)
    (label : Site) (xs : List (Option (Tree α op) × Tree α op)) (fallback : Tree α op) :
    eval o scope (.select label xs fallback) =
      labelled label (search label o.truth (alternatives o scope xs) (eval o scope fallback)) := by
  rw [eval]

end Production.Standard.General.Resolved
