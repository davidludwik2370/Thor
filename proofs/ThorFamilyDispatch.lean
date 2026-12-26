import ThorFamilyPlan
import ThorSharedRender

/- Execute the installed rule order on the typed integer projection. The
   traversal depth is block/declaration/binary, independent of list length. -/
namespace ThorFamilyDispatch
open ThorFamilyPlan
open ThorInput (word Edit)
open ThorSharedRender (result mark control View)
open ThorRenderSteps (Render Handler nested)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

inductive Node where
  | block
  | decl (s : Stmt)
  | binary (op : UInt8)
  | ret (pos : Nat)

def tags : Node → String × String × Bool
  | .block => ("Block","",true)
  | .decl _ => ("Declaration","",true)
  | .binary op => ("Binary",String.singleton (Char.ofNat op.toNat),true)
  | .ret _ => ("Return","",true)

abbrev Visit := Render Node Unit (List Edit) Unit
def run (v : Visit) (n : Node) := (v n ()).2.toOption
def children (c : Chain) := c.lines.map Node.decl ++ [Node.ret c.last]
def probe (c : Chain) (v : Visit) : Node → Handler Unit (List Edit) Unit
  | .block => control false true 0 (fun _ => (children c).mapM (run v))
  | .ret p => control true false p (fun _ => none)
  | _ => control false false 0 (fun _ => none)

def fallback (v : Visit) : Visit := fun i _ => match i with
  | .decl s => ((),result (mark s.marker (run v (.binary s.op))))
  | .binary _ => ((),.ok [])
  | _ => ((),.error ())

def walk (c : Chain) := nested true tags (fun _ _ => false) (probe c) fallback
    (fun _ _ => ((),.error ()))
def edits (c : Chain) := run (walk c 3) .block
def changeAt (s : Stmt) : Edit := ⟨s.marker,s.marker+1,[61]⟩
def changes (c : Chain) :=
  c.lines.map changeAt ++ [Edit.mk c.last c.last (word "return ")]

theorem decl (c : Chain) (x : Stmt) (ok : ThorScalar.supported x.op) :
    run (walk c 2) (.decl x) = some [changeAt x] := by
  obtain ⟨p,op⟩ := x
  simp [ThorScalar.supported] at ok
  rcases ok with (rfl|rfl)|rfl <;> rfl

theorem ordered (c : Chain) (ok : ∀ s ∈ c.lines, ThorScalar.supported s.op = true) :
    edits c = some (changes c) := by
  have inductionStep (ss : List Stmt) (good : ∀ s ∈ ss, ThorScalar.supported s.op = true) :
      (ss.map Node.decl ++ [Node.ret c.last]).mapM (run (walk c 2)) =
      some (ss.map (fun s => [changeAt s]) ++ [[⟨c.last,c.last,word "return "⟩]]) := by
    induction ss with
    | nil => rfl
    | cons s ss ih =>
      rewrite [List.map_cons,List.cons_append,List.mapM_cons,decl c s (good s (by simp)),
        ih (fun a m => good a (List.mem_cons_of_mem _ m))]
      rfl
  have h := inductionStep c.lines ok
  have entry : edits c = (result (((children c).mapM (run (walk c 2))).map List.flatten)).toOption := rfl
  rw [entry,children,h]
  have flat (xs : List Stmt) : (xs.map (fun s => [changeAt s])).flatten = xs.map changeAt := by
    induction xs with
    | nil => rfl
    | cons a as ih => simp [ih]
  simp [result,changes,List.flatten_append,flat,Except.toOption]

theorem ops {xs used} (ok : ThorScalar.well used xs) (p x) :
    ∀ s ∈ (shape p x xs).lines, ThorScalar.supported s.op = true := by
  induction xs generalizing used p x with
  | nil => simp [shape]
  | cons a as ih =>
    simp only [ThorScalar.well,Bool.and_eq_true_iff] at ok
    simp only [shape,List.mem_cons]
    rintro s (rfl|h)
    · exact ok.1.2
    · exact ih ok.2 _ _ _ h

def view (raw : List Nat) (p : Plan) : Option View := do
  -- Procedure type, field list, field, name, input type. The result
  -- list and its field precede the result type.
  let input := p.owner + 5
  return ⟨raw,p.start,p.splitAt,← edits p.chain,p.param,p.qual,p.owner,input,input+3⟩
end ThorFamilyDispatch
