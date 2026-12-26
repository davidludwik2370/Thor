import ThorTypedRewrites

/- Independent occurrences. A rewrite inside a continuation may leave an
   identical subtree in the protected body untouched, and vice versa. -/
namespace ThorTyped.Flow

structure Edit (c : Config) (x y : Instr) : Prop where
  first : ∀ policy i fs s,
    targetStep c policy ⟨.exec x i,fs,s⟩ = targetStep c policy ⟨.exec y i,fs,s⟩
  type : ∀ h, inspect c h x = inspect c h y
  exit : delivers x = delivers y

-- At a loop header the next stack frame stores the *current* program.
-- Relate the guards separately, then re-establish the relation on re-entry.
inductive Patch (c : Config) : Instr → Instr → Prop where
  | abort : Patch c (.abortAt p) (.abortAt p)
  | nop : Patch c .nop .nop
  | discard : Patch c (.discard x) (.discard x)
  | batch : Patch c (.batch p ds xs) (.batch p ds xs)
  | snapshot : Patch c (.snapshot x) (.snapshot x)
  | post : Patch c (.toPost l) (.toPost l)
  | leave : Patch c (.leaveLoop l) (.leaveLoop l)
  | mutate : Patch c (.mutate p op) (.mutate p op)
  | block : Patch c a b → Patch c r s → Patch c (.block a r) (.block b s)
  | test : Patch c a b → Patch c r s → Patch c (.test g a r) (.test g b s)
  | header : (∀ i, Odin.eval c i g = Odin.eval c i k) →
      (∀ h, reg c h .flag g = reg c h .flag k) → Patch c j d → Patch c a b →
      Patch c (.header l g j a) (.header l k d b)
  | protect : Patch c a b → Patch c r s → Patch c (.protect p a r) (.protect p b s)
  | pin : Patch c a b → Patch c (.pin p x k w a) (.pin p x k w b)
  | invoke : Patch c a b → Patch c r s →
      Patch c (.invoke p n xs ks a k r) (.invoke p n xs ks b k s)
  | edit : Edit c x y → Patch c y z → Patch c x z

namespace Patch
variable {c : Config} {x y : Instr}

theorem unchanged (c : Config) (x : Instr) : Patch c x x := by
  induction x <;> constructor! <;> first | assumption | exact fun _ => rfl

theorem shapes (rel : Patch c x y) : delivers x = delivers y ∧
    ∀ h, inspect c h x = inspect c h y := by
  induction rel with
  | edit e _ ih => exact ⟨e.exit.trans ih.1,fun h => (e.type h).trans (ih.2 h)⟩
  | _ =>
    simp only [delivers,inspect]
    all_goals
      repeat' first | apply And.intro | intro
      all_goals simp_all

inductive Stack (c : Config) : List (Frame Instr) → List (Frame Instr) → Prop where
  | nil : Stack c [] []
  | seq : Patch c a b → Stack c fs gs → Stack c (.thenDo a i::fs) (.thenDo b i::gs)
  | loop : Patch c j d → Patch c a b → Stack c fs gs →
      Stack c (.loop l j a i::fs) (.loop l d b i::gs)
  | handler : Patch c a b → Stack c fs gs → Stack c (.handler p a i::fs) (.handler p b i::gs)
  | restore : Stack c fs gs → Stack c (.restore r::fs) (.restore r::gs)
  | caller : Patch c a b → Stack c fs gs →
      Stack c (.caller p n k a i::fs) (.caller p n k b i::gs)

inductive Together (c : Config) : Cursor Instr → Cursor Instr → Prop where
  | exec : Patch c a b → Stack c fs gs → Together c ⟨.exec a i,fs,s⟩ ⟨.exec b i,gs,s⟩
  | out : Stack c fs gs → Together c ⟨.out r,fs,s⟩ ⟨.out r,gs,s⟩

variable {fs gs : List (Frame Instr)}

theorem resume (stk : Stack c fs gs) (r : Signal) (s : State) :
    Together c (pop r fs s) (pop r gs s) := by
  cases stk with
  | nil => exact .out .nil
  | loop post body tail =>
    cases r with
    | jump j k =>
      cases j <;> simp only [pop,ordinary,ite_true] <;> split <;>
        first | exact .exec post (.seq body tail) | exact .out tail
    | result r => cases r <;>
        first | exact .exec post (.seq body tail) | exact .out tail | exact .out .nil
  | caller rest tail =>
    cases r with
    | jump => exact .out tail
    | result r =>
      cases r <;> try exact .out .nil
      · exact .out tail
      rename_i v
      cases v <;> first | exact .exec rest tail | exact .out tail
  | handler d tail =>
    cases r with
    | jump => exact .exec d (.restore tail)
    | result r => cases r <;> first | exact .exec d (.restore tail) | exact .out .nil
  | seq a tail =>
    cases r with
    | jump => exact .out tail
    | result r => cases r <;> first | exact .exec a tail | exact .out tail | exact .out .nil
  | restore tail =>
    cases r with
    | jump => exact .out tail
    | result r => cases r <;> first | exact .out tail | exact .out .nil

theorem run (rel : Patch c x y) (stk : Stack c fs gs)
    (policy : Storage.Policy) (i : Input) (s : State) :
    Together c (targetStep c policy ⟨.exec x i,fs,s⟩) (targetStep c policy ⟨.exec y i,gs,s⟩) := by
  induction rel with
  | edit e _ ih => rw [e.first]; exact ih
  | nop | abort | discard | post | leave | mutate => exact .out stk
  | snapshot =>
    simp only [targetStep,ret]
    split <;> exact .out stk
  | batch =>
    simp only [targetStep]
    split <;> exact .out stk
  | block a b => exact .exec a (.seq b stk)
  | protect a d => exact .exec a (.handler d stk)
  | pin a =>
    simp only [targetStep,Flow.pin]
    split <;> first | exact .exec a stk | exact .out stk
  | invoke a r =>
    simp only [targetStep,Batch.once,Batch.collect]
    split
    · unfold enter
      split
      · exact .out stk
      · split
        · exact .exec a (.caller r stk)
        · exact .out stk
    · exact .out stk
  | test a b =>
    simp only [targetStep,branch]
    split
    · split <;> first | exact .exec a stk | exact .exec b stk
    · exact .out stk
    · exact .out stk
  | header ev ty j a =>
    simp only [targetStep,ev,guardLoop]
    split
    · exact .exec a (.loop j (.header ev ty j a) stk)
    all_goals exact .out stk

theorem nextPair {m n : Cursor Instr} (h : Together c m n) (policy : Storage.Policy) :
    Together c (targetStep c policy m) (targetStep c policy n) := by
  cases h with
  | exec rel stk => exact run rel stk policy _ _
  | out stk => exact resume stk _ _

theorem equalDepth (h : Stack c fs gs) : fs.length = gs.length := by
  induction h <;> simp_all

theorem paths {m n : Cursor Instr} (h : Together c m n) (policy : Storage.Policy) :
    path (targetStep c policy) m = path (targetStep c policy) n := by
  funext t
  have later : Together c (advance (targetStep c policy) m t) (advance (targetStep c policy) n t) := by
    induction t with
    | zero => exact h
    | succ _ ih => exact nextPair ih policy
  unfold path
  generalize advance (targetStep c policy) m t = a at *
  generalize advance (targetStep c policy) n t = b at *
  cases later with
  | exec _ stk | out stk => simp [observe,equalDepth stk]

-- A set of independently checked edits can be made inside a chosen compiled
-- region. The original code may retain other occurrences of the very same term.
theorem preserves {b : Stmt} {emit : Source.Expr → Odin.Term}
    (e : Contexts.Linked c emit) (rel : Patch c x (compile emit b))
    (policy : Storage.Policy) (i : Input) (h : Interface) :
    admissible c ⟨h,x⟩ = valid c ⟨h,b⟩ ∧
    path (targetStep c policy) (start x i) = path (source c policy) (start b i) := by
  constructor
  · simp only [admissible,valid,rel.shapes.2,rel.shapes.1,checked e,coverage]
  · exact (paths (.exec rel .nil) policy).trans (allPaths e policy (start b i))

end Patch
end ThorTyped.Flow
