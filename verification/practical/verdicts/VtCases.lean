import VtRoutes

namespace Practical.Verdicts.Cases
open PartC Production Production.Standard Flow Vetting
set_option autoImplicit false

open Rights
def site (i : Nat) : Site := ("/p/main.thor",i,i+1)
def value : Value := ⟨"bytes",[17,41],[]⟩
def empty : Heap := ⟨⟨[],[],[],[],[],[]⟩,1⟩
def root := (claim empty 3 5 value).1
def active := (claim empty 3 5 value).2
def left := {root with size := 1,owner := none}
def right := {left with base := {left.base with offset := 1}}
def notes : Notes := ⟨[root],some (left,[right]),some ⟨[right,root],1,true⟩⟩

-- Two executable starts. The first allocates before choosing an arm.
-- Releasing on one arm rejoins the other at the same load instruction.
inductive Outcome where
  | clean | trap | abort | opaque | gap | freed | nilCall | diverge
  deriving DecidableEq
structure Scenario where
  one : Outcome := .clean
  zero : Outcome := .clean
  extra : Outcome := .clean
  deriving DecidableEq
inductive PC where
  | initial | branch | extra | read | done | loop
  deriving DecidableEq

def effect (o : Outcome) (atSite : Nat) (family : Bool) : Instruction PC :=
  match o with
  | .clean => if family then .advance (some (site atSite)) none .read else .stop (.returned [])
  | .trap => .stop (.trapped (site atSite) "bounds")
  | .abort => .stop (.exit 1)
  | .opaque => .opaque (site atSite) none .done
  | .gap => .stop (.failed "unresolved")
  | .freed => .release (site atSite) root .read
  | .nilCall => .indirect (site atSite) none .done
  | .diverge => .advance none none .loop

def machine (s : Scenario) : Machine where
  Control := PC
  pointerBytes := 8
  positive := by decide
  start
    | .start args state =>
      if state.external.isEmpty then some (if args.isEmpty then .initial else .extra) else none
    | _ => none
  next pc n := match pc with
    | .initial => .allocate (site 1) 3 5 value (fun _ => .branch)
    | .branch => if n == 0 then effect s.zero 2 true else effect s.one 3 true
    | .extra => effect s.extra 4 false
    | .read => .load (site 5) left 0 1 "bytes" (fun _ => .done)
    | .done => .stop (.returned [])
    | .loop => .advance none none .loop

def hasBranch (pc : PC) := pc == .branch
def plan (s : Scenario) : Probe.Plan (machine s) where
  fork := hasBranch
  covers := by
    intro pc i
    change PC at pc
    cases pc <;> try exact .inl rfl
    cases i with
    | zero => exact .inl rfl
    | succ => exact .inr ⟨rfl,rfl⟩

def main : Path.Start := ⟨[],[]⟩
def another : Path.Start := ⟨["extra"],[]⟩
theorem domain (s : Scenario) {q} (entered : Entry (machine s) q) :
    q = (empty,PC.initial) ∨ q = (empty,PC.extra) := by
  obtain ⟨args,bytes,_,hit⟩ := entered
  cases bytes with
  | cons => contradiction
  | nil =>
    cases args with
    | nil => exact .inl (Option.some.inj hit.symm)
    | cons => exact .inr (Option.some.inj hit.symm)

def roots (s : Scenario) : Search.Enumeration (machine s) where
  examples := [main,another]
  full := by
    intro q yes
    rcases domain s yes with rfl|rfl
    · exact .head _
    · exact .tail _ (.head _)

def search (s : Scenario) (fuel : Nat := 6) : Search.Search (machine s) :=
  ⟨plan s,some (roots s),fuel,[]⟩
def log (s : Scenario) (fuel : Nat := 6) := Search.result (search s fuel)

def states : List (Heap × PC) :=
  [(empty,.initial),(empty,.extra),(active,.branch),(active,.read),(active,.done)]

def sameState (a b : Heap × PC) := decide (a = b)

theorem exactState (a b : Heap × PC) (yes : sameState a b) : a = b :=
  of_decide_eq_true yes

def table (s : Scenario) (k : Method := .statement) (rows := states)
    (n := notes) (spent := 0) : Table.Table (machine s) where
  plan := plan s
  roots := roots s
  method := k
  rows := [⟨rows,fun _ => n⟩]
  same := sameState
  faithful := exactState
  alreadySpent := spent

end Practical.Verdicts.Cases
