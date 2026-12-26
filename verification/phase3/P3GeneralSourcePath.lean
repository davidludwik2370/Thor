import P3GeneralSourceLocal
import P3GeneralSourceOperands

namespace Production.Standard.General.Source.Raw
open ThorFrontParse (Tree)
open Sequence.Fold
set_option autoImplicit false

namespace Local

-- Follow one actual expression path. Entering a nested block computes
-- its own answers. The outer scope keeps its existing identities.
def advance (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit) (sub : Substitution)
    (t : Tree) (env : Lexical) (i : Nat) : Option (Tree × Lexical) := do
  if ["Block","Case"].contains (header t).kind then
    let b ← block u sub t
    let sel ← passes s a u env sub b
    let (next,frame) ← cursor b sel.collecting sel.checking i
    return (next,push s a u b env frame)
  let (next,frames) ← step u ⟨sub,a,fun _ => none,fun _ => none⟩ t env.frames i
  return (next,{env with frames})

def walk (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit) (sub : Substitution) :
    Tree → Lexical → List Nat → Option (Tree × Lexical)
  | t,env,[] => some (t,env)
  | t,env,i::rest => do
    let (next,inner) ← advance s a u sub t env i
    walk s a u sub next inner rest

theorem split {s a u sub t env pre rest} :
    walk s a u sub t env (pre ++ rest) =
    (walk s a u sub t env pre).bind (fun (x,e) => walk s a u sub x e rest) := by
  induction pre generalizing t env with
  | nil => rfl
  | cons i is ih =>
    simp only [List.cons_append,walk,bind,Option.bind_assoc]
    rw [show (fun pair : Tree × Lexical => walk s a u sub pair.1 pair.2 (is ++ rest)) =
      fun pair => (walk s a u sub pair.1 pair.2 is).bind
        (fun (x,e) => walk s a u sub x e rest) from funext (fun _ => ih)]

structure Cursor where
  answers : Catalog.Answers
  unit : Frontend.Unit
  term : Tree
  scope : Lexical

def atUse (s : Universe) (file : String) (indices : List Nat) : Option Cursor := do
  let a := Question.answers (← Question.solve s)
  let (u,t) ← Reference.Surface.Opened.unique s.files (fun x => path x.1 == file)
  let (x,env) ← walk s a u [] t (outermost s a) indices
  return ⟨a,u,x,env⟩

def name (s : Universe) (file : String) (indices : List Nat) : Option Names.Entry := do
  let c ← atUse s file indices
  resolve s c.answers (← useAt c.unit c.term c.scope.frames)

def scalarAt (s : Universe) (file : String) (indices : List Nat) : Option Constant := do
  let c ← atUse s file indices
  scalarIn c.scope.frames s c.answers c.answers c.unit c.scope.value c.term

def operand (s : Universe) (file : String) (indices : List Nat) : Option Operand := do
  let c ← atUse s file indices
  Body.Switch.elaborate c.unit (Operand.within s c.answers c.unit c.scope.frames c.scope.value) c.term

end Local
end Production.Standard.General.Source.Raw
