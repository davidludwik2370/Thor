import ThorCalls

/- Stage 5. Source unfolds the selected body on entry. Target code uses
   a compiled table and continuations. No call is unrolled by the proof. -/
namespace ThorFrames
open ThorCalls

inductive Op where
  | load (index : Nat)
  | push (n : Nat)
  | cast (t : Kind)
  | combine (t : Kind) (sub : Bool)
  | branch (past : Nat)
  | skip (count : Nat)
  | call (s : Site)
  deriving Repr, DecidableEq

abbrev Code := List Op

def fork (a b : Code) : Code :=
  .branch (a.length+1) :: a ++ (.skip b.length :: b)

def schedule : Plan → Code
  | .fetch i => [.load i]
  | .number i => [.push i]
  | .convert t x => schedule x ++ [.cast t]
  | .binary t sub a b => schedule a ++ schedule b ++ [.combine t sub]
  | .pack a b => schedule a ++ schedule b
  | .ifZero a b => fork (schedule a) (schedule b)
  | .enter s args => schedule args ++ [.call s]

def emit : Plan → Code → Code
  | .fetch i,k => .load i :: k
  | .number i,k => .push i :: k
  | .convert t x,k => emit x (.cast t :: k)
  | .binary t sub a b,k => emit a (emit b (.combine t sub :: k))
  | .pack a b,k => emit a (emit b k)
  | .ifZero a b,k =>
    let yes := emit a []
    let no := emit b []
    .branch (yes.length+1) :: (yes ++ (.skip no.length :: (no ++ k)))
  | .enter s args,k => emit args (.call s :: k)

theorem continuation (b : Plan) (k : Code) : emit b k = schedule b ++ k := by
  induction b generalizing k <;> simp_all [emit,schedule,fork]

abbrev Table := List (Key × Code)
abbrev Lookup := Key → Option Code

def source (g : Graph) : Lookup := fun k => (g.lookup k).map schedule

def compile (g : Graph) : Table := g.map fun (k,b) => (k,emit b [])

def target (tbl : Table) : Lookup := fun k => tbl.lookup k

theorem selection (g : Graph) : target (compile g) = source g := by
  funext k
  induction g with
  | nil => rfl
  | cons pair xs ih =>
    obtain ⟨i,b⟩ := pair
    cases h : (k == i) <;> simp [target,compile,source,continuation,h,List.lookup] at *; exact ih
def wrap (t : Kind) (n : Int) : Int :=
  let half := if t == .wide then (2:Int)^63 else 2^31
  (n + half) % (half + half) - half

structure Frame where
  key : Key
  locals : List Int
  code : Code
  values : List Int := []
  deriving Repr

inductive Result where
  | running
  | returned (xs : List Int)
  | trapped
  | invalid
  deriving Repr, DecidableEq

structure State where
  now : Frame
  saved : List Frame := []
  trace : List Site := []
  status : Result := .running
  deriving Repr

def beginCall (atKey : Lookup) (q : State) (site : Site) (next : Code) : State :=
  let f := q.now
  let fail := { q with status := Result.invalid }
  let caller := { f with code := next, values := f.values.drop site.argc }
  if f.key != site.owner || f.values.length < site.argc || !bound site then fail else
  let q' := { q with trace := site :: q.trace }
  match site.selected with
  | none => { q' with status := .trapped }
  | some k =>
    match atKey k with
    | some c =>
      let args := (f.values.take site.argc).reverse
      { q' with now := ⟨k,args,c,[]⟩, saved := caller :: q.saved }
    | none => fail

def finishCall (q : State) : State :=
  if q.now.values.length != q.now.key.results.length then { q with status := .invalid }
  else match q.saved with
    | [] => { q with status := .returned q.now.values.reverse }
    | f::fs => { q with now := { f with values := q.now.values ++ f.values }, saved := fs }

-- For an edge of any closed graph the lookup succeeds even on a back
-- edge. Enter with exactly its actual arguments. A pre-existing left
-- operand and the caller's remaining work stay in the suspended frame.
theorem crossing {g : Graph} {s : Site} {k b callee}
    (ok : closed g) (node : (k,b) ∈ g) (edge : s ∈ uses b)
    (someKey : s.selected = some callee)
    (xs vs : List Int) (rest next : Code) (log saved) (arity : s.argc ≤ vs.length) :
    ∃ plan, g.lookup callee = some plan ∧ callee.results = s.results ∧
      beginCall (target (compile g)) ⟨⟨k,xs,rest,vs⟩,saved,log,.running⟩ s next =
      ⟨⟨callee,(vs.take s.argc).reverse,schedule plan,[]⟩,
       ⟨k,xs,next,vs.drop s.argc⟩::saved,s::log,.running⟩ := by
  obtain ⟨⟨owner,valid⟩,binding⟩ := every_edge ok node edge
  obtain ⟨plan,lookup,result,_⟩ := linked valid someKey
  refine ⟨plan,lookup,result,?_⟩
  rw [selection]
  simp [beginCall,owner,binding,source,someKey,lookup,Nat.not_lt.mpr arity]

theorem restore (f caller : Frame) (fs log) (arity : f.values.length = f.key.results.length) :
    finishCall ⟨f,caller::fs,log,.running⟩ =
      ⟨{ caller with values := f.values ++ caller.values },fs,log,.running⟩ := by
  simp [finishCall,arity]

theorem null_guard (l) (q : State) (s : Site) (c) (h : s.selected = none) (owner : q.now.key = s.owner)
    (args : s.argc ≤ q.now.values.length) (b : bound s) :
    (beginCall l q s c).status = .trapped := by
  simp [beginCall,owner,h,b,Nat.not_lt.mpr args]

def step (lookup : Lookup) (q : State) : State :=
  let f := q.now
  let bad := { q with status := Result.invalid }
  if q.status != .running then q else
  match f.code with
  | [] => finishCall q
  | op::rest =>
    let put := fun xs => { q with now := { f with values := xs, code := rest } }
    let jump := fun n => { q with now := { f with code := rest.drop n } }
    match op, f.values with
    | .load i,xs => match f.locals[i]? with
      | some v => put (v::xs)
      | none => bad
    | .push n,xs => put (n::xs)
    | .cast t,x::xs => put (wrap t x::xs)
    | .combine t sub,y::x::xs => put (wrap t (if sub then x-y else x+y)::xs)
    | .branch n,_ => jump (if f.locals.head? == some 0 then 0 else n)
    | .skip n,_ => jump n
    | .call s,_ => beginCall lookup q s rest
    | _,_ => bad

def advance (l : Lookup) (q : State) : Nat → State
  | 0 => q
  | n+1 => step l (advance l q n)

def infinite (l : Lookup) (q : State) := ∀ n, (advance l q n).status = .running

def agrees (g : Graph) (tbl : Table) :=
  (∀ q n, advance (target tbl) q n = advance (source g) q n) ∧
  (∀ q, infinite (target tbl) q ↔ infinite (source g) q)

def check (g : Graph) (tbl : Table) := decide (compile g = tbl)

theorem recursion {g t} (ok : check g t = true) : agrees g t := by
  have eq : compile g = t := of_decide_eq_true ok
  unfold agrees
  rw [← eq,selection]
  exact ⟨fun _ _ => rfl,fun _ => Iff.rfl⟩

-- A direct self-call consumes its argument and pushes a fresh continuation.
-- The infinite-path statement is non-vacuous, including growing stacks.
theorem repeats (k : Key) (s : Site) (l : Lookup) (x : Int) (saved trace)
    (key : s.owner = k) (toSelf : s.selected = some k) (one : s.argc = 1)
    (b : bound s) (lookup : l k = some [.load 0,.call s]) :
    step l (step l ⟨⟨k,[x],[.load 0,.call s],[]⟩,saved,trace,.running⟩) =
      ⟨⟨k,[x],[.load 0,.call s],[]⟩,⟨k,[x],[],[]⟩::saved,s::trace,.running⟩ := by
  simp [step,beginCall,key,toSelf,one,b,lookup]

theorem shift (l q n) : advance l q (n+1) = advance l (step l q) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (step l) ih

theorem diverges (k : Key) (s : Site) (l : Lookup) (x : Int)
    (key : s.owner = k) (toSelf : s.selected = some k) (one : s.argc = 1)
    (b : bound s) (lookup : l k = some [.load 0,.call s]) :
    infinite l ⟨⟨k,[x],[.load 0,.call s],[]⟩,[],[],.running⟩ := by
  have all : ∀ n saved trace,
      (advance l ⟨⟨k,[x],[.load 0,.call s],[]⟩,saved,trace,.running⟩ n).status = .running := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro saved trace
      match n with
      | 0 => rfl
      | 1 => simp [advance,step]
      | n+2 =>
        rw [shift,shift,repeats k s l x saved trace key toSelf one b lookup]
        exact ih n (by omega) _ _
  exact fun n => all n [] []

end ThorFrames
