import ThorControl

/- Lexical ownership and promotion at the lowering boundary. Slots are
   resolved identities. Roots are generations, never physical addresses.
   As in ThorSemantics, a fatal trap has no cleanup postcondition. -/
namespace ThorStorage
open ThorSemantics VetGenerations

-- A target defer runs against the final slot, even after reassignment.
-- The caller has captured the allocator, not the original slice header.
def deferred (body cleanup : Cmd) : Cmd := fun s =>
  let (r,t) := body s
  let leave := fun _ : Unit => fun u => (r,u)
  match r with
  | .ok _ | .error (.returned _) | .error (.brk _) | .error (.cont _) =>
      ThorSemantics.bind cleanup leave t
  | _ => (r,t)

theorem lexical (a b : Cmd) : deferred a b = scope a b := by
  funext s
  unfold deferred scope
  cases a s with
  | mk r t => cases r with
    | ok => rfl
    | error e => cases e <;> rfl

theorem last_owner (body : Cmd) (s t : World) (x : Nat) (h : Header)
    (r : Except Stop Unit) (exit : body s = (r,t)) (regular : unwind r)
    (owns : requireHeader x true t = (.ok h,t)) :
    deferred body (release x) s = (r,{t with heap := t.heap.drop h.root}) := by
  simp [lexical, scope, exit, regular, release, ThorSemantics.bind, owns]

-- Connect the same ownership premise used by vet to the lowered defer.
-- Other live generations survive. Every prior view of this one expires.
theorem cleanup_frame (body : Cmd) (s t : World) (slot : Nat) (h : Header)
    (r : Except Stop Unit) (exit : body s = (r,t)) (regular : unwind r)
    (bound : t.heap.get slot = some h) (proof : Allows t.heap h true) :
    let final := deferred body (release slot) s
    final.1 = r ∧
    (∀ root, root ≠ h.root → final.2.heap.alive root = t.heap.alive root) ∧
    (∀ v : View, v.header.root = h.root → ∀ i, (readAt v i final.2).1 = .error .invalid) := by
  have admitted := (admission slot true t h).mpr ⟨bound,proof⟩
  rw [last_owner body s t slot h r exit regular admitted]
  refine ⟨rfl,?_,?_⟩
  · intro root other
    simp [dropped,VetOwnership.retire,other]
  · intro v alias i
    simp [readAt,locate,ThorSemantics.bind,dropped,VetOwnership.retire,alias]

theorem relocated (s : World) (x : Nat) (v : View) (h : Header) (i : Int)
    (owns : requireHeader x true s = (.ok h,s)) (alias : v.header.root = h.root) :
    let t := (transfer x x s).2
    (readAt v i t).1 = .error .invalid ∧ requireHeader x true t =
      (.ok ⟨s.heap.live.length,true⟩,t) ∧ contents t ⟨s.heap.live.length,true⟩ = contents s h := by
  obtain ⟨expired,get,live,vals⟩ := move_preserves s x x v h i owns alias
  exact ⟨expired,(admission ..).mpr ⟨get,live,fun _ => rfl⟩,vals⟩

-- Promote a tree of allocations: detach exactly one whole owned block
-- or copy a view. Every occurrence gets a distinct destination identity.
inductive Tree where
  | nil
  | node (data : List Int) (children rest : Tree)
  deriving DecidableEq

inductive Layout where
  | nil
  | block (id : Nat) (detached : Bool) (data : List Int) (children rest : Layout)

def flatten : Layout → Tree
  | .nil => .nil
  | .block _ _ xs a b => .node xs (flatten a) (flatten b)

def roots : Layout → List Nat
  | .nil => []
  | .block id _ _ a b => id :: (roots a ++ roots b)

def count : Tree → Nat
  | .nil => 0
  | .node _ a b => 1 + count a + count b

def promote (take : Nat → Bool) : Tree → Nat → Layout
  | .nil, _ => .nil
  | .node xs a b, i => .block i (take i) xs (promote take a (i+1))
      (promote take b (i+1+count a))

theorem rebuild (take : Nat → Bool) (v : Tree) (i : Nat) :
    flatten (promote take v i) = v ∧ roots (promote take v i) = List.range' i (count v) := by
  induction v generalizing i with
  | nil => simp [flatten,promote,roots,count]
  | node xs a b ha hb =>
    obtain ⟨fa,ra⟩ := ha (i+1)
    obtain ⟨fb,rb⟩ := hb (i+1+count a)
    simp only [promote,flatten,roots,fa,fb,ra,rb,count]
    rw [show 1 + count a + count b = count a + count b + 1 by omega, List.range'_succ,
        ← List.range'_append]
    simp

theorem distinct (take : Nat → Bool) (v : Tree) (i : Nat) :
    (roots (promote take v i)).Nodup := by
  rw [(rebuild take v i).2]
  exact List.nodup_range' 1 (by decide)

inductive Source where
  | owner (slot init : Nat)
  | temporary (slot format print : Nat)
  | clone (input result : Nat)

inductive Target where
  | register (init slot cleanup : Nat)
  | captureOne (format slot print cleanup : Nat)
  | scratch (input result : Nat)
  deriving DecidableEq

def lower : Source → Target
  | .owner x a => .register a x x
  | .temporary x f p => .captureOne f x p x
  | .clone x y => .scratch x y

structure Env where
  init : Nat → Nat → Cmd
  use : Nat → Nat → Cmd
  body : Cmd
  input : Nat → Action View

-- An argument to clone can be a strict subview. Capture the argument once,
-- then read its current payload. Never promote the entire backing block.
def payload (v : View) : Action (List Int) := fun s =>
  let xs := contents s v.header
  if s.heap.alive v.header.root && v.base + v.size ≤ xs.length then
    (.ok ((xs.drop v.base).take v.size),s)
  else (.error .invalid,s)

theorem clone_view (v : View) (s : World) (dst : Nat)
    (live : s.heap.alive v.header.root)
    (bounds : v.base + v.size ≤ (contents s v.header).length) :
    let t := (ThorSemantics.bind (payload v) (allocate dst) s).2
    t.heap.get dst = some ⟨s.heap.live.length,true⟩ ∧
    contents t ⟨s.heap.live.length,true⟩ = ((contents s v.header).drop v.base).take v.size ∧
    s.heap.live.length ≠ v.header.root := by
  have fresh := (allocated s.heap dst).1
  simp [ThorSemantics.bind,payload,live,bounds]
  simp [allocate,contents,State.fresh,State.get]
  intro eq
  rw [eq,live] at fresh
  contradiction

def source (e : Env) : Source → Cmd
  | .owner x a => seq (e.init a x) (scope e.body (release x))
  | .temporary x f p => seq (e.init f x) (scope (e.use p x) (release x))
  | .clone x y => ThorSemantics.bind (e.input x) fun v =>
      ThorSemantics.bind (payload v) (allocate y)

def target (e : Env) : Target → Cmd
  | .register a x d => seq (e.init a x) (deferred e.body (release d))
  | .captureOne f x p d => seq (e.init f x) (deferred (e.use p x) (release d))
  | .scratch x y => ThorSemantics.bind (e.input x) fun v =>
    ThorSemantics.bind (payload v) fun xs s =>
      match flatten (promote (fun _ => true) (.node xs .nil .nil) s.heap.live.length) with
      | .node data _ _ => allocate y data s
      | .nil => stop .invalid s

def Sound (s : Source) (t : Target) := ∀ e, target e t = source e s

theorem replay (s : Source) (t : Target) (h : lower s = t) : Sound s t := by
  subst t
  intro e
  cases s <;> simp [lower,target,source,lexical,(rebuild ..).1]

end ThorStorage
