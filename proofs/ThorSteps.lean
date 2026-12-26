import ThorTree

/- Stage 4 control. Resolve labels to lexical identities before this pass.
   There is no bound on the number of frames or back edges. A primitive
   (for example a call with an incomplete derivation) can still stop with
   .limit. This is neither divergence nor a completed result. -/
namespace ThorSteps
open ThorSemantics ThorTree ThorValues
open ThorExpr (Value)
local notation "nextA" => ThorSemantics.bind

inductive Delivery where
  | direct (arity : Nat)
  | named (slots : List Nat) (promote : Bool)

def give (xs : Value) : Cmd := stop (.returned (xs.map Scalar.num))

def snapshot (d : Delivery) : Cmd :=
  match d with
  | .direct 0 => give []
  | .direct _ => stop .rejected
  | .named ids _ => nextA (readSlots ids) give

def saveValues (native : Bool) (d : Delivery) (xs : Value) : Cmd :=
  match d with
  | .direct n => if xs.length = n then give xs else stop .rejected
  | .named ids _ =>
    if xs.length = ids.length then
      let places := ids.map ThorEvaluation.Place.localVar
      let write := if native then ThorEvaluation.writeList else ThorEvaluation.stores
      ThorSemantics.seq (write places xs) (give xs)
    else stop .rejected

theorem save_order (d : Delivery) (xs : Value) :
    saveValues true d xs = saveValues false d xs := by
  cases d <;> simp [saveValues,ThorEvaluation.written]

-- The lower endpoint and exclusive stop are mathematical counters. A
-- closed maximum uses an exclusive stop *above* the machine maximum.
structure Range where
  low : Int
  past : Int

def rangeOf (closed : Bool) : Result → Action Range
  | some [a,b] => done ⟨a, if closed then b+1 else b⟩
  | _ => stop .rejected

-- Typed index guards execute on entry, never when leaving the prior trip.
def visit (target : Bool) (width id : Nat) (n : Nat) : Cmd :=
  let set := fun (i : Nat) => assign id .integer (.num i)
  if target then ThorExpr.narrow width n set
  else if n < 2^width then set n else stop .trap

theorem index (w i n : Nat) : visit true w i n = visit false w i n := by
  simp [visit,ThorExpr.visited]

inductive Block where
  | nothing
  | write (dst : List ThorInput.Term) (rhs : Tree)
  | leave (values : Tree)
  | tail (values : Tree)
  | naked
  | jump (isBreak : Bool) (label : Nat)
  | chain (first rest : Block)
  | branch (guard : Tree) (yes no : Block)
  | later (cleanup rest : Block)
  | loop (label : Nat) (guard : Tree) (body post : Block)
  | range (label id : Nat) (ends : Tree) (closed : Bool) (body : Block)
  | enumerate (label width index : Nat) (count : Tree) (body : Block)

-- Execution contexts contain delayed commands, not their caused effects.
-- In particular scope does not run or snapshot the cleanup at entry.
inductive Plan where
  | act (a : Cmd)
  | chain (a b : Plan)
  | branch (guard : Action Bool) (yes no : Plan)
  | scope (body cleanup : Plan)
  | loop (label : Nat) (guard : Action Bool) (body post : Plan)
  | over (label : Nat) (bounds : Action Range) (set : Int → Cmd) (body : Plan)

def zeroTo (v : Result) := nextA (single v) fun n =>
  if n < 0 then stop .rejected else done (Range.mk 0 n)

def bindInt (id : Nat) (x : Int) := assign id .integer (.num x)

def source (c : Context) (d : Delivery) : Block → Plan
  | .nothing => .act (done ())
  | .write dst x => .act (assignSource c dst x)
  | .leave x | .tail x => .act (nextA (eval c 0 x) fun r => nextA (need r) (saveValues false d))
  | .naked => .act (snapshot d)
  | .jump b l => .act (stop (if b then .brk l else .cont l))
  | .chain a b => .chain (source c d a) (source c d b)
  | .branch g a b => .branch (nextA (eval c 0 g) test) (source c d a) (source c d b)
  | .later a b => .scope (source c d b) (source c d a)
  | .loop l g b p => .loop l (nextA (eval c 0 g) test) (source c d b) (source c d p)
  | .range l i ends closed b => .over l (nextA (eval c 0 ends) (rangeOf closed))
      (bindInt i) (source c d b)
  | .enumerate l w i n b => .over l (nextA (eval c 0 n) zeroTo)
      (fun j => visit false w i j.toNat) (source c d b)

def returnCode (c : Context) (d : Delivery) (x : Tree) : Plan :=
  .act (compile c 0 x fun r => nextA (need r) (saveValues true d))

def target (c : Context) (d : Delivery) : Block → Plan
  | .nothing => .act (done ())
  | .write dst x => .act (assignTarget c dst x)
  | .leave x => returnCode c d x
  | .tail x => returnCode c d x
  | .naked => .act (snapshot d)
  | .jump b l => .act (stop (if b then .brk l else .cont l))
  | .chain a b => .chain (target c d a) (target c d b)
  | .branch g a b => .branch (compile c 0 g test) (target c d a) (target c d b)
  | .later a b => .scope (target c d b) (target c d a)
  | .loop l g b p => .loop l (compile c 0 g test) (target c d b) (target c d p)
  | .range l i ends closed b => .over l (compile c 0 ends (rangeOf closed))
      (bindInt i) (target c d b)
  | .enumerate l w i n b => .over l (compile c 0 n zeroTo)
      (fun j => visit true w i j.toNat) (target c d b)

theorem structure_preserved (c : Context) (d : Delivery) (b : Block) :
    target c d b = source c d b := by
  have saved : saveValues true d = saveValues false d := funext (save_order d)
  induction b <;> simp only [source,target,returnCode, *,nesting,ThorTree.capture,save,index]

abbrev Signal := Except Stop Unit
inductive Frame where
  | run (code : Plan)
  | pending (cleanup : Plan)
  | resume (reason : Signal)
  | back (label : Nat) (next : Plan)

structure State where
  todo : List Frame
  reason : Signal
  world : World

def start (p : Plan) (s : World) : State := ⟨[.run p],.ok (),s⟩

def runPlan (p : Plan) (todo : List Frame) (s : World) : State :=
  match p with
  | .act a => let (r,t) := a s; ⟨todo,r,t⟩
  | .chain a b => ⟨.run a :: .run b :: todo,.ok (),s⟩
  | .scope body cleanup => ⟨.run body :: .pending cleanup :: todo,.ok (),s⟩
  | .branch g a b => match g s with
    | (.ok test,t) => ⟨.run (if test then a else b) :: todo,.ok (),t⟩
    | (.error e,t) => ⟨todo,.error e,t⟩
  | .loop label g b post => match g s with
    | (.ok false,t) => ⟨todo,.ok (),t⟩
    | (.ok true,t) => ⟨.run b :: .back label (.chain post p) :: todo,.ok (),t⟩
    | (.error e,t) => ⟨todo,.error e,t⟩
  | .over label bounds set b => match bounds s with
    | (.error e,t) => ⟨todo,.error e,t⟩
    | (.ok r,t) =>
      if r.low < r.past then
        let more := Plan.over label (done {r with low := r.low+1}) set b
        ⟨.run (.act (set r.low)) :: .run b :: .back label more :: todo,.ok (),t⟩
      else ⟨todo,.ok (),t⟩

def backEdge (l : Nat) (p : Plan) (k : List Frame) (r : Signal) (s : World) : State :=
  match r with
  | .ok () => ⟨.run p::k,.ok (),s⟩
  | .error (.cont n) => if n = l then ⟨.run p::k,.ok (),s⟩ else ⟨k,r,s⟩
  | .error (.brk n) => if n = l then ⟨k,.ok (),s⟩ else ⟨k,r,s⟩
  | _ => ⟨k,r,s⟩

def step (q : State) : State :=
  let ⟨todo,r,s⟩ := q
  match todo with
  | [] => q
  | .run p :: k => match r with
    | .ok () => runPlan p k s
    | .error e => ⟨k,.error e,s⟩
  | .pending cleanup :: k =>
    if unwind r then ⟨.run cleanup :: .resume r :: k,.ok (),s⟩ else ⟨k,r,s⟩
  | .resume e :: k => match r with
    | .ok () => ⟨k,e,s⟩
    | .error _ => ⟨k,r,s⟩
  | .back l p :: k => backEdge l p k r s

-- The stack grows only at the reached scope. Normal completion resumes
-- the saved exit. A trap during cleanup discards the pending return.
theorem lifo (a b : Plan) (s : World) (k : List Frame) (r : Signal) (h : unwind r) :
    step ⟨.pending b :: .pending a :: k,r,s⟩ =
      ⟨.run b :: .resume r :: .pending a :: k,.ok (),s⟩ := by
  simp [step,h]

theorem resumed (k : List Frame) (r : Signal) (s : World) :
    step ⟨.resume r::k,.ok (),s⟩ = ⟨k,r,s⟩ ∧
    step ⟨.resume r::k,.error .trap,s⟩ = ⟨k,.error .trap,s⟩ := ⟨rfl,rfl⟩

theorem outer_jump (l n : Nat) (p : Plan) (k : List Frame) (s : World) (h : n ≠ l) :
    step ⟨.back l p::k,.error (.cont n),s⟩ = ⟨k,.error (.cont n),s⟩ ∧
    step ⟨.back l p::k,.error (.brk n),s⟩ = ⟨k,.error (.brk n),s⟩ := by
  simp [step,backEdge,h]

theorem matching_jump (l : Nat) (p : Plan) (k : List Frame) (s : World) :
    step ⟨.back l p::k,.error (.cont l),s⟩ = ⟨.run p::k,.ok (),s⟩ ∧
    step ⟨.back l p::k,.error (.brk l),s⟩ = ⟨k,.ok (),s⟩ := by
  simp [step,backEdge]

def advance (q : State) : Nat → State
  | 0 => q
  | n+1 => step (advance q n)

def finish (d : Delivery) (q : State) : Signal × World :=
  match q.reason,d with
  | .ok (), .direct 0 => (q.reason,q.world)
  | .ok (), _ => (.error .rejected,q.world)
  | .error (.returned _), .named _ true => snapshot d q.world
  | _,_ => (q.reason,q.world)

theorem delivery (ids : List Nat) (xs : List Scalar) (s : World) :
    finish (.named ids false) ⟨[],.error (.returned xs),s⟩ = (.error (.returned xs),s) ∧
    finish (.named ids true) ⟨[],.error (.returned xs),s⟩ =
      nextA (readSlots ids) give s := ⟨rfl,rfl⟩

def observe (d : Delivery) (q : State) :=
  if q.todo.isEmpty then some (finish d q) else none

theorem stable (d : Delivery) (q : State) (n : Nat) (r)
    (h : observe d q = some r) : observe d (advance q n) = some r := by
  cases q with | mk k e s =>
    cases k with
    | nil =>
      have idle : advance ⟨[],e,s⟩ n = ⟨[],e,s⟩ := by
        induction n with | zero => rfl | succ n ih => rw [advance,ih]; rfl
      rw [idle]
      exact h
    | cons => simp [observe] at h

def Reaches (d : Delivery) (q : State) (r : Signal × World) :=
  ∃ n, observe d (advance q n) = some r

private theorem extend (q : State) (i j : Nat) :
    advance q (i+j) = advance (advance q i) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ,advance,ih,advance]

theorem unique (q : State) (d : Delivery) (x y : Signal × World)
    (a : Reaches d q x) (b : Reaches d q y) : x = y := by
  obtain ⟨i,h⟩ := a
  obtain ⟨j,k⟩ := b
  have a' := stable _ _ j _ h
  have b' := stable _ _ i _ k
  rw [← extend,Nat.add_comm,extend,b'] at a'
  exact (Option.some.inj a').symm

def Infinite (q : State) :=
  ∃ path : Nat → State, path 0 = q ∧ ∀ n, (path n).todo ≠ [] ∧ path (n+1) = step (path n)

theorem unbounded (q : State) (d : Delivery) :
    Infinite q ↔ ∀ n, observe d (advance q n) = none := by
  constructor
  · rintro ⟨path,first,more⟩ n
    have eq : advance q n = path n := by
      induction n with
      | zero => exact first.symm
      | succ n ih => rw [advance,ih,(more n).2]
    simp [eq,observe,(more n).1]
  · intro h
    refine ⟨advance q,rfl,fun n => ⟨?_,rfl⟩⟩
    intro e
    have fail := h n
    simp [observe,e] at fail

-- A constructive witness. After the matching continue the post action
-- runs before the next guard. The cycle closes from every initial world.
def forever (s : World) : State :=
  start (.loop 0 (done true) (.act (stop (.cont 0))) (.act (done ()))) s

theorem spinning (s : World) : Infinite (forever s) := by
  apply (unbounded _ (.direct 0)).2
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 => rfl
    | k+5 =>
      have cycle : advance (forever s) 5 = forever s := by rfl
      rw [Nat.add_comm,extend,cycle]
      exact ih k (by omega)

def Equivalent (d : Delivery) (a b : Plan) : Prop :=
  ∀ s, (∀ n, advance (start a s) n = advance (start b s) n) ∧
    (∀ r, Reaches d (start a s) r ↔ Reaches d (start b s) r) ∧
    (Infinite (start a s) ↔ Infinite (start b s))

theorem simulation (c : Context) (d : Delivery) (b : Block) :
    Equivalent d (source c d b) (target c d b) := by
  rw [structure_preserved]
  exact fun _ => ⟨fun _ => rfl,fun _ => Iff.rfl,Iff.rfl⟩

end ThorSteps
