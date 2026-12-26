import ThorTypedSteps

namespace ThorTyped
namespace Flow

variable {P Q : Type}

def Frame.map (f : P → Q) : Frame P → Frame Q
  | .thenDo b i => .thenDo (f b) i
  | .loop l post b i => .loop l (f post) (f b) i
  | .handler p d i => .handler p (f d) i
  | .restore r => .restore r
  | .caller p name dest b i => .caller p name dest (f b) i

def Phase.map (f : P → Q) : Phase P → Phase Q
  | .exec b i => .exec (f b) i
  | .out r => .out r

def Cursor.map (f : P → Q) (m : Cursor P) : Cursor Q :=
  ⟨m.pc.map f,m.stack.map (Frame.map f),m.state⟩

-- All pending continuations, including the caller's environment and
-- a saved return across a deferred computation, travel with the program.
theorem unwind (f : P → Q) (r : Signal) (fs : List (Frame P)) (s : State) :
    pop r (fs.map (Frame.map f)) s = (leave r fs s).map f := by
  cases fs with
  | nil => simp [pop,leave,Cursor.map,Phase.map]
  | cons frame fs =>
    cases frame with
    | loop l post again i =>
      cases r with
      | jump j k => cases j <;> by_cases h : k = l <;>
          simp [pop,leave,Frame.map,Cursor.map,Phase.map,ordinary,h,Ne.symm]
      | result v => cases v <;> rfl
    | caller p n d k i =>
      cases r with
      | jump => rfl
      | result v =>
        cases v <;> try rfl
        rename_i v
        cases v <;> rfl
    | _ =>
      cases r with
      | jump => rfl
      | result v => cases v <;> rfl

theorem mapOutcome (f : P → Q) (fs : List (Frame P)) (o : Observation) :
    (outcome fs o).map f = outcome (fs.map (Frame.map f)) o := rfl

theorem mapReturn (f : P → Q) (fs : List (Frame P)) (o : Observation) :
    (ret fs o).map f = ret (fs.map (Frame.map f)) o := by
  obtain ⟨r,s⟩ := o
  cases r <;> rfl

theorem mapBranch (f : P → Q) (i : Input) (fs : List (Frame P)) (a b : P) (o : Observation) :
    (branch i fs a b o).map f = branch i (fs.map (Frame.map f)) (f a) (f b) o := by
  obtain ⟨r,s⟩ := o
  cases r <;> try rfl
  rename_i v
  cases v <;> try rfl
  rename_i flag
  cases flag <;> rfl

theorem mapLoop (f : P → Q) (i : Input) (fs : List (Frame P)) (l : Nat)
    (a b loop : P) (o : Observation) :
    (guardLoop i fs l a b loop o).map f =
    guardLoop i (fs.map (Frame.map f)) l (f a) (f b) (f loop) o := by
  obtain ⟨r,s⟩ := o
  cases r <;> try rfl
  rename_i v
  cases v <;> try rfl
  rename_i flag
  cases flag <;> rfl

theorem mapPin (f : P → Q) (p : Site) (x : Nat) (k : Key) (w : Bool) (a : P)
    (i : Input) (fs : List (Frame P)) (s : State) :
    (pin p x k w a i fs s).map f = pin p x k w (f a) i (fs.map (Frame.map f)) s := by
  unfold pin
  split <;> rfl

theorem mapEntry (f : P → Q) (p : Site) (name : Key) (params : List Key)
    (a : P) (dest : Key) (b : P) (i : Input) (fs : List (Frame P))
    (args : List Action) (s : State) :
    (Batch.collect args (fun r t => ⟨.out (.result r),fs,t⟩)
      (enter p name params a dest b i fs) s).map f =
    Batch.save (fun r t => ⟨.out (.result r),fs.map (Frame.map f),t⟩)
      args (enter p name params (f a) dest (f b) i (fs.map (Frame.map f))) s := by
  rw [Batch.once]
  unfold Batch.collect
  split
  · unfold enter
    split
    · rfl
    · split <;> rfl
  · rfl

variable {c : Config} {emit : Source.Expr → Odin.Term}

theorem listActions (law : Contexts.Linked c emit) (i : Input) (xs : List Source.Expr) :
    (xs.map emit).map (Odin.eval c i) = xs.map (Source.eval c i) := by
  induction xs <;> simp_all only [List.map_cons,List.map_nil,law.actions]

theorem step (law : Contexts.Linked c emit) (policy : Storage.Policy) (m : Cursor Stmt) :
    targetStep c policy (m.map (compile emit)) = (source c policy m).map (compile emit) := by
  obtain ⟨pc,fs,s⟩ := m
  cases pc with
  | out r => exact unwind _ r fs s
  | exec b i =>
    cases b with
    | jump j => cases j <;> rfl
    | assign p ds xs =>
      simp only [targetStep,Cursor.map,Phase.map,source,compile,List.length_map,listActions law]
      by_cases h : ds.length = xs.length
      · rw [ite_eq_left h,ite_eq_left h,Batch.simultaneous p _ _ (by simp [h])]
        rfl
      · rw [ite_eq_right h,ite_eq_right h]
    | loop l g a post =>
      simp only [targetStep,source,Cursor.map,Phase.map,compile,law.actions]
      exact (mapLoop (compile emit) i fs l a post (.loop l g a post) _).symm
    | _ =>
      simp only [source,targetStep,Cursor.map,Phase.map,compile,law.actions,Storage.same,
        listActions law,List.map_cons,Frame.map] <;>
        first | rfl | exact (mapEntry _ _ _ _ _ _ _ _ _ _ _).symm
              | exact (mapReturn _ _ _).symm | exact (mapBranch _ _ _ _ _ _).symm
              | exact (mapPin _ _ _ _ _ _ _ _ _).symm

end Flow
end ThorTyped
