import ThorProducts
namespace Products
open ThorSemantics ThorCompose ThorProducts

def a : Field := ⟨["items","0","amount"],"Amount"⟩
def b : Field := ⟨["items","1","amount"],"Amount"⟩
def shape : Shape := .group (.group (.group .padding (.leaf a)) (.group .padding (.leaf b))) .padding

example : projections shape [] = [a,b] := by rfl
example : projections shape [] ≠ [a,⟨b.path,"int"⟩] := by decide +kernel

def event (n : Nat) (v : α) : Plan α :=
  .shared (ThorSemantics.bind (mark n) fun _ => done v)

-- The right operand changes the value under the saved place. The indexed
-- expression cannot run again, nor can an earlier read supply the old 5.
def update : Update where
  place := event 1 0
  rhs := .letIn (event 2 ()) fun _ =>
    .letIn (.shared (assign 0 .integer (.num 40))) fun _ =>
    .shared (done (fun f => if f = a then 2 else 3))
  read i := .letIn (.shared (ThorCore.integer i)) fun x =>
    .shared (done (fun f => if f = a then x else 6))
  fieldOp _ x y := .shared (done (x+y))
  store i rows := if i = 0 ∧ rows = [(a,42),(b,9)] then event 3 () else .shared (stop .rejected)

def observe (c : Cmd) :=
  let (r,s) := c {vars := [(0,.num 5)]}
  (r,s.trace)

example : observe (source update shape) = (.ok (),[1,2,3]) := by rfl
example : observe (target update shape) = (.ok (),[1,2,3]) := by rfl

def failingOp (f : Field) (x y : Int) : Plan Int :=
  if f = a then .letIn (event 4 ()) (fun _ => .shared (stop .trap)) else event 5 (x+y)
def failing : Update := { update with fieldOp := failingOp }
example : observe (target failing shape) = (.error .trap,[1,2,4]) := by rfl
example : observe (source failing shape) = (.error .trap,[1,2,4]) := by rfl
example : fill (fun _ => event 9 7) (projections .padding []) [] {} = (.ok [],{}) := by rfl
end Products
