import ThorTypedSimulation

namespace ThorTyped
namespace Flow

-- A sample contains the full public state plus the current pending exit
-- and depth. Successive samples expose *all* joins, not just termination.
structure Sample where
  state : State
  pending : Option Signal
  depth : Nat

def Sample.final (s : Sample) : Option Signal :=
  if s.depth = 0 then s.pending else none

abbrev Path := Nat → Sample

def Infinite (path : Path) : Prop :=
  (∀ n, (path n).final = none) ∨
  ∃ n tail, (path n).final = some (.result (.diverges tail))

def observe {P : Type} (m : Cursor P) : Sample :=
  ⟨m.state,match m.pc with | .exec .. => none | .out r => some r,m.stack.length⟩

variable {P Q : Type}

def advance (tick : Cursor P → Cursor P) (m : Cursor P) : Nat → Cursor P
  | 0 => m
  | n+1 => tick (advance tick m n)

def path (tick : Cursor P → Cursor P) (m : Cursor P) : Path :=
  fun n => observe (advance tick m n)

def start (b : P) (i : Input) : Cursor P := ⟨.exec b i,[],⟨i.memory,[]⟩⟩

def Stable (tick : Cursor P → Cursor P) :=
  ∀ r s, tick ⟨.out r,[],s⟩ = ⟨.out r,[],s⟩

theorem sourceStable (c : Config) (policy : Storage.Policy) : Stable (source c policy) := by
  intro r s
  simp [source,leave]

theorem targetStable (c : Config) (policy : Storage.Policy) : Stable (targetStep c policy) :=
  fun _ _ => rfl

theorem finalStays {tick : Cursor P → Cursor P} (stable : Stable tick)
    (m : Cursor P) (n : Nat) (r : Signal) (done : (path tick m n).final = some r)
    (more : Nat) : advance tick m (n+more) = advance tick m n := by
  have fixed : tick (advance tick m n) = advance tick m n := by
    unfold path at done
    generalize advance tick m n = x at *
    rcases x with ⟨a,fs,s⟩
    cases a <;> cases fs <;> simp [observe,Sample.final] at done
    exact stable _ _
  induction more with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ,advance,ih,fixed]

theorem prefixStable (f : Cursor P → Cursor P) (m : Cursor P) (n : Nat) :
    (List.range (n+1)).map (path f m) =
      (List.range n).map (path f m) ++ [path f m n] := by
  simp [List.range_succ]

variable {c : Config} {emit : Source.Expr → Odin.Term}

-- This is a contextual result. The starting stack may include any number
-- of pending handlers, earlier transfers, shadowed caller bindings and posts.
theorem everyJoin (law : Contexts.Linked c emit) (policy : Storage.Policy)
    (m : Cursor Stmt) (n : Nat) :
    advance (targetStep c policy) (m.map (compile emit)) n =
      (advance (source c policy) m n).map (compile emit) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [advance,advance,ih,step law]

theorem allPaths (law : Contexts.Linked c emit) (policy : Storage.Policy) (m : Cursor Stmt) :
    path (targetStep c policy) (m.map (compile emit)) = path (source c policy) m := by
  funext n
  unfold path
  rw [everyJoin law]
  generalize advance (source c policy) m n = x
  rcases x with ⟨pc,_,_⟩
  cases pc <;> simp [observe,Cursor.map,Phase.map]

theorem divergence (law : Contexts.Linked c emit) (policy : Storage.Policy) (m : Cursor Stmt) :
    Infinite (path (targetStep c policy) (m.map (compile emit))) ↔
    Infinite (path (source c policy) m) := by rw [allPaths law]

theorem replacement {f : List Nat → Source.Expr → Source.Expr} {g : List Nat → Odin.Term → Odin.Term}
    (left : ∀ pos, Contexts.SourceLaw c (f pos)) (bridge : Contexts.Linked c emit)
    (right : ∀ pos, Contexts.TargetLaw c (g pos)) (policy : Storage.Policy) (m : Cursor Stmt) :
    let out := fun e => Contexts.odin g [] (emit (Contexts.thor f [] e))
    path (targetStep c policy) (m.map (compile out)) = path (source c policy) m :=
  allPaths (Contexts.replace left bridge right) policy m

-- This is independent of any test bound. The loop emits a cleanup event
-- each iteration. A finite truncation cannot supply the premise.
def forever (p : Site) : Stmt :=
  .loop 0 (.flag true) (.deferAt p .skip (.jump true 0)) .skip

theorem cycle (c : Config) (policy : Storage.Policy) (p : Site) (i : Input) (s : State) :
    advance (source c policy) ⟨.exec (forever p) i,[],s⟩ 9 =
      ⟨.exec (forever p) i,[],fired p s⟩ := by rfl

theorem plus (tick : Cursor P → Cursor P) (m : Cursor P) (a b : Nat) :
    advance tick m (a+b) = advance tick (advance tick m a) b := by
  induction b with
  | zero => rfl
  | succ _ ih => rw [Nat.add_succ,advance,advance,ih]

theorem recurring (c : Config) (policy : Storage.Policy) (p : Site) (i : Input) (n : Nat) :
    advance (source c policy) (start (forever p) i) (9*n) =
      ⟨.exec (forever p) i,[],⟨i.memory,List.replicate n (.cleanup p)⟩⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,plus,ih,cycle]
    simp [fired,List.replicate_succ']

theorem runsForever (c : Config) (policy : Storage.Policy) (p : Site) (i : Input) :
    Infinite (path (source c policy) (start (forever p) i)) := by
  left
  intro n
  cases h : (path (source c policy) (start (forever p) i) n).final with
  | none => rfl
  | some r =>
    have fixed := finalStays (sourceStable c policy) _ n r h (8*n)
    rw [show n+8*n = 9*n by omega,recurring] at fixed
    unfold path at h
    rw [← fixed] at h
    contradiction

structure Program (P : Type) where
  api : Interface
  code : P

structure Call where
  input : Input
  policy : Storage.Policy

def valid (c : Config) (p : Program Stmt) : Bool :=
  p.api.ok c && check c {api := p.api} p.code && (p.api.result == .unit || returns p.code)

def admissible (c : Config) (p : Program Instr) : Bool :=
  p.api.ok c && inspect c {api := p.api} p.code && (p.api.result == .unit || delivers p.code)

def thor : ThorBoundary.Meaning (Program Stmt) Config Call Interface Path where
  valid c p := valid c p = true
  api _ p := p.api
  permits c p i := accepts c p.api i.input = true
  observes c p i o := path (source c i.policy) (start p.code i.input) = o

def odin : ThorBoundary.Meaning (Program Instr) Config Call Interface Path where
  valid c p := admissible c p = true
  api _ p := p.api
  permits c p i := accepts c p.api i.input = true
  observes c p i o := path (targetStep c i.policy) (start p.code i.input) = o

def buildWith (f : Config → Source.Expr → Odin.Term) (c : Config)
    (p : Program Stmt) : Option (Program Instr) :=
  if valid c p then some ⟨p.api,compile (f c) p.code⟩ else none

theorem translate (f : Config → Source.Expr → Odin.Term)
    (law : ∀ c, Contexts.Linked c (f c)) : ThorBoundary.Correct thor odin (buildWith f) := by
  intro cfg p ok
  change valid cfg p = true at ok
  refine ⟨⟨p.api,compile (f cfg) p.code⟩,by simp [buildWith,ok],?_,rfl,
    fun _ h => h,fun _ _ => ⟨_,rfl⟩,?_⟩
  · change admissible cfg _ = true
    simpa only [admissible,checked (law cfg),coverage,valid] using ok
  · intro i _ o observed
    exact (allPaths (law cfg) i.policy (start p.code i.input)).symm.trans observed

theorem correct : ThorBoundary.Correct thor odin (buildWith lower) :=
  translate lower Contexts.canonical

end Flow
end ThorTyped
