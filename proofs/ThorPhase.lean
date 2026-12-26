import ThorResolve

/- Replay a successful native scalar evaluation, barrier or reconstructed
   result. The accepted arithmetic fragment fits in signed Odin int. The
   helper computation is specified by its inputs, not supplied as an oracle. -/
namespace ThorPhase
open ThorSemantics

inductive Input where
  | literal (n : Nat)
  | branch (selector pattern yes no : Nat)
  deriving DecidableEq

def eval : Input → Nat
  | .literal n => n
  | .branch x p y z => if x = p then y else z

def emitted : Input → Nat
  | .literal n => n
  | .branch x p y z => if (x == p) then y else z

theorem choice (x : Input) : emitted x = eval x := by
  cases x <;> simp [emitted,eval]

def value (x : Nat) := Scalar.num x

-- Every row is a distinct freshly reconstructed singleton, even if two
-- computed values compare equal.
def rows : List Nat → ThorStorage.Tree
  | [] => .nil
  | n::ns => .node [Int.ofNat n] .nil (rows ns)

inductive Source where
  | select (x : Input)
  | scalar (request : Request) (x : Input) (scale bias : Nat)
  | nested (x : Nat) (offsets : List Nat)

inductive Target where
  | select (x : Input)
  | literal (v : Nat)
  | residual (x : Input) (scale bias : Nat)
  | reject
  | blocks (vs : List Nat)
  deriving DecidableEq

def lower : Source → Target
  | .select x => .select x
  | .scalar r x m b =>
    match selectPhase r with
    | .execute => .literal (eval x * m + b)
    | .runtime => .residual x m b
    | .reject => .reject
  | .nested x ks => .blocks (ks.map (x+·))

abbrev Result := Action Scalar × ThorStorage.Tree

def source : Source → Result
  | .select x => (done (value (eval x)),.nil)
  | .scalar r x m b =>
    let v := value (eval x * m + b)
    (stage r (fun _ => some v) (done v),.nil)
  | .nested x ks => (done (value ks.length),rows (ks.map (x+·)))

def target (fresh : Nat) : Target → Result
  | .select x => (done (value (emitted x)),.nil)
  | .literal v => (done (value v),.nil)
  | .residual x m b => (done (value (emitted x * m + b)),.nil)
  | .reject => (stop .rejected,.nil)
  | .blocks vs => (done (value vs.length),
      ThorStorage.flatten (ThorStorage.promote (fun _ => false) (rows vs) fresh))

def Sound (s : Source) (t : Target) := ∀ fresh, target fresh t = source s

theorem replay (s : Source) (t : Target) (h : lower s = t) : Sound s t := by
  subst t
  intro fresh
  cases s with
  | select => simp [lower,target,source,choice]
  | scalar r x m b => cases p : selectPhase r <;> simp [lower,p,target,source,stage,choice]
  | nested => simp [lower,target,source,(ThorStorage.rebuild ..).1]

-- Keys stand for complete inputs (including negative dependencies).
-- No theorem assumes an implementation hash is injective. A concrete
-- hit must establish key equality and the validity of the payload.
structure Key where
  sourceBytes : List UInt8
  dependencies : List (String × Option (List UInt8))
  toolchain : String
  machine : String
  flags : List String
  request : Request
  deriving DecidableEq

abbrev Cache := List (Key × Option Scalar)
abbrev Compute := Key → Option Scalar

def Valid (f : Compute) (c : Cache) := ∀ k v, (k,v) ∈ c → v = f k

def store (f : Compute) (k : Key) (c : Cache) : Cache := (k,f k)::c

theorem update (f : Compute) (k : Key) (c : Cache) (ok : Valid f c) :
    Valid f (store f k c) := by
  intro x v hv
  simp [store] at hv
  rcases hv with ⟨rfl,rfl⟩ | h
  · rfl
  · exact ok _ _ h

theorem invalidate (f : Compute) (k k' : Key) (c : Cache) (different : k ≠ k') :
    (store f k c).lookup k' = c.lookup k' := by
  simp [store,List.lookup,show (k' == k) = false by simp [Ne.symm different]]

def fetch (f : Compute) (c : Cache) (k : Key) : Option Scalar :=
  (c.lookup k).getD (f k)

theorem hit (f : Compute) (c : Cache) (k : Key) (ok : Valid f c) :
    fetch f c k = f k := by
  induction c with
  | nil => rfl
  | cons a cs ih =>
    obtain ⟨x,v⟩ := a
    by_cases h : k = x
    · subst x
      simpa [fetch,List.lookup] using ok k v (by simp)
    · have rest : Valid f cs := fun a b ab => ok a b (by simp [ab])
      simpa [fetch,List.lookup,show (k == x) = false by simp [h]] using ih rest

theorem warm (f : Compute) (c : Cache) (k : Key) (ok : Valid f c) (runtime : Action Scalar) :
    stage k.request (fun _ => fetch f c k) runtime =
    stage k.request (fun _ => f k) runtime := by
  exact cache_hit _ _ _ _ (fun _ => hit f c k ok)

end ThorPhase
