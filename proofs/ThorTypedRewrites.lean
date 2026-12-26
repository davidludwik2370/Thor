import ThorTypedPaths

/- A local statement rewrite need only match the *first* transition.
   Rebuild every enclosing instruction, continuation and back edge.
   No assumption about the complete paths of either program is needed. -/
namespace ThorTyped
namespace Flow

def visit (f : Instr → Instr) : Instr → Instr
  | .block a b => f (.block (visit f a) (visit f b))
  | .test g a b => f (.test g (visit f a) (visit f b))
  | .header l g j b => .header l g (visit f j) (visit f b)
  | .protect p b d => f (.protect p (visit f b) (visit f d))
  | .pin p x k w b => f (.pin p x k w (visit f b))
  | .invoke p n xs ks b k r => f (.invoke p n xs ks (visit f b) k (visit f r))
  | .nop => f .nop
  | .abortAt p => f (.abortAt p)
  | .discard x => f (.discard x)
  | .batch p ds xs => f (.batch p ds xs)
  | .snapshot x => f (.snapshot x)
  | .toPost l => f (.toPost l)
  | .leaveLoop l => f (.leaveLoop l)
  | .mutate p op => f (.mutate p op)

structure Local (c : Config) (f : Instr → Instr) : Prop where
  first : ∀ policy x i fs s,
    targetStep c policy ⟨.exec (f x) i,fs,s⟩ = targetStep c policy ⟨.exec x i,fs,s⟩
  type : ∀ h x, inspect c h (f x) = inspect c h x
  exit : ∀ x, delivers (f x) = delivers x

variable {c : Config} {f : Instr → Instr}

theorem visitReturns (law : Local c f) (x : Instr) : delivers (visit f x) = delivers x := by
  induction x <;> simp only [visit,law.exit,delivers, *]

theorem visitTyped (law : Local c f) (h : Scope) (x : Instr) :
    inspect c h (visit f x) = inspect c h x := by
  induction x generalizing h <;> simp only [visit,law.type,inspect,visitReturns law, *]

theorem visitStep (law : Local c f) (policy : Storage.Policy) (m : Cursor Instr) :
    targetStep c policy (m.map (visit f)) = (targetStep c policy m).map (visit f) := by
  rcases m with ⟨pc,fs,s⟩
  cases pc with
  | out r =>
    change pop r _ _ = (pop r fs s).map (visit f)
    have eq : pop r fs s = leave r fs s := by
      have idPhase (x : Phase Instr) : x.map id = x := by cases x <;> rfl
      have idFrame : Frame.map (id : Instr → Instr) = id := by
        funext y
        cases y <;> rfl
      simpa [Cursor.map,idPhase,idFrame] using unwind id r fs s
    rw [eq]
    exact unwind (visit f) r fs s
  | exec x i =>
    change targetStep c policy ⟨.exec (visit f x) i,_,_⟩ = _
    cases x with
    | header l g j b =>
      exact (mapLoop (visit f) i fs l b j (.header l g j b) (Odin.eval c i g s)).symm
    | test g a b =>
      rw [visit,law.first]
      exact (mapBranch (visit f) i fs a b (Odin.eval c i g s)).symm
    | snapshot x =>
      rw [visit,law.first]
      exact (mapReturn (visit f) fs (Odin.eval c i x s)).symm
    | pin p x k w b =>
      rw [visit,law.first]
      exact (mapPin (visit f) p x k w b i fs s).symm
    | invoke p n xs ks b k r =>
      rw [visit,law.first]
      have lift := mapEntry (visit f) p n ks b k r i fs (xs.map (Odin.eval c i)) s
      rw [← Batch.once] at lift
      exact lift.symm
    | batch p ds xs =>
      rw [visit,law.first]
      simp only [targetStep]
      split <;> rfl
    | _ => rw [visit,law.first]; rfl

theorem anywhere (law : Local c f) (policy : Storage.Policy) (m : Cursor Instr) :
    path (targetStep c policy) (m.map (visit f)) = path (targetStep c policy) m := by
  have steps (n : Nat) :
      advance (targetStep c policy) (m.map (visit f)) n =
      (advance (targetStep c policy) m n).map (visit f) := by
    induction n with
    | zero => rfl
    | succ _ ih => rw [advance,advance,ih,visitStep law]
  funext n
  unfold path
  rw [steps]
  generalize advance (targetStep c policy) m n = x
  rcases x with ⟨pc,_,_⟩
  cases pc <;> simp [observe,Cursor.map,Phase.map]

-- A concrete example flips constant tests and exchanges their arms.
-- This retains static checking of the unchosen branch.
def flip : Instr → Instr
  | .test (.constant b) x y => .test (.constant (!b)) y x
  | x => x

theorem flipLaw (c : Config) : Local c flip where
  first _ x _ _ _ := by
    unfold flip
    split
    · rename_i b _ _
      cases b <;> rfl
    · rfl
  type h x := by
    unfold flip
    split
    · simp [inspect,reg,Contexts.localT,Odin.infer,Bool.and_comm]
    · rfl
  exit x := by
    unfold flip
    split
    · simp [delivers,Bool.and_comm]
    · rfl

-- Compose expression and statement rewrites, including in nested handlers.
theorem composed {emit : Source.Expr → Odin.Term} (e : Contexts.Linked c emit)
    (law : Local c f) (policy : Storage.Policy) (b : Stmt) (i : Input) (h : Scope) :
    inspect c h (visit f (compile emit b)) = check c h b ∧
    path (targetStep c policy) (start (visit f (compile emit b)) i) =
      path (source c policy) (start b i) := by
  exact ⟨(visitTyped law h _).trans (checked e h _),
    (anywhere law policy (start (compile emit b) i)).trans (allPaths e policy (start b i))⟩

end Flow
end ThorTyped
