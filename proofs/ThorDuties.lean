import ThorLifetime

/- Normal exits of a resolved slice procedure. The implementation produces
   paths without consulting the attribute. Returning the unchanged header
   may hand off a ticket OR lend a view. The entry and result permissions
   must agree on that interpretation. -/
namespace ThorDuties

inductive Permission where
  | absent | read | write | exclusive | consume | take | drain
  deriving Repr, DecidableEq
inductive Result where
  | unit | view | owned | slot
  deriving Repr, DecidableEq
inductive Guard where
  | always | reply (value : Bool)
  deriving Repr, DecidableEq

structure Claim where
  input : Permission
  result : Result := .unit
  condition : Guard := .always
  deriving Repr, DecidableEq

inductive Access where
  | read (index : Nat)
  | write (index value : Nat)
  deriving Repr, DecidableEq

inductive End where
  | keep | free | insert | rows | header | window (lo : Nat) | fresh (n : Nat)
  deriving Repr, DecidableEq

structure Path where
  touches : List Access := []
  last : End := .keep
  reply : Option Bool := none
  deriving Repr, DecidableEq

def fires : Guard → Option Bool → Bool
  | .always, _ => true
  | .reply x, y => y == some x

inductive Effect where
  | keep | free | move | insert | rows | view | fresh
  deriving Repr, DecidableEq

def promise (c : Claim) (reply : Option Bool) : Option Effect := do
  if c.condition != .always then
    guard (reply.isSome && (c.input == .consume || c.input == .take))
  let yes := fires c.condition reply
  match c.input, c.result with
  | .absent,.owned => return .fresh
  | .take,.slot => return if yes then .insert else .keep
  | .take,.owned => guard (c.condition == .always); return .move
  | .take,.unit | .consume,.unit => return if yes then .free else .keep
  | .drain,.unit => return .rows
  | .read,.view | .write,.view | .exclusive,.view => return .view
  | .read,.unit | .write,.unit | .exclusive,.unit => return .keep
  | .read,.owned | .write,.owned | .exclusive,.owned => return .fresh
  | _,_ => none

def witness : End → List Effect
  | .keep => [.keep]
  | .insert => [.insert]
  | .free => [.free]
  | .rows => [.rows]
  | .header => [.view,.move]
  | .window _ => [.view]
  | .fresh _ => [.fresh]

def canTouch (p : Permission) : Access → Bool
  | .read _ => p != .absent && p != .drain
  | .write .. => p == .write || p == .exclusive || p == .take || p == .consume

inductive Issue where
  | permission | signature | ownership | allocation | unused | missing
  | lifetime | whole | conflict | occupied | outstanding | capture | ticket
  deriving Repr, DecidableEq

def checkPath (c : Claim) (p : Path) : Option Issue :=
  if !p.touches.all (canTouch c.input) then some .permission
  else match promise c p.reply with
  | none => some .signature
  | some e => if (witness p.last).contains e then none else some .ownership

def Meets (c : Claim) (p : Path) : Prop :=
  (∀ a ∈ p.touches, canTouch c.input a = true) ∧
  ∃ e, promise c p.reply = some e ∧ e ∈ witness p.last

theorem branch {p : Prop} [Decidable p] {a b : Option Issue} :
    (if p then a else b) = none ↔ (p → a = none) ∧ (¬p → b = none) := by
  split <;> simp_all

theorem exact_path (c p) : checkPath c p = none ↔ Meets c p := by
  unfold checkPath Meets
  cases h : promise c p.reply <;> simp [branch] <;> grind

theorem mismatch (c p) : (∃ i, checkPath c p = some i) ↔ ¬ Meets c p := by
  rw [← exact_path]
  cases checkPath c p <;> simp

theorem read_only {p r} (ok : Meets ⟨.read,r,.always⟩ p) (i v) :
    Access.write i v ∉ p.touches := by
  intro h
  have := ok.1 _ h
  simp [canTouch] at this

theorem guarded {p g} (ok : Meets ⟨.take,.slot,.reply g⟩ p) :
    ∃ b, p.reply = some b ∧ p.last = (if b = g then .insert else .keep) := by
  obtain ⟨_,e,h,m⟩ := ok
  cases p with
  | mk t last reply =>
    cases reply <;> cases last <;> simp [promise,guard,Option.bind_eq_some_iff,fires,witness] at h m ⊢ <;> grind

theorem consumed {p} (ok : Meets ⟨.consume,.unit,.always⟩ p) : p.last = .free := by
  obtain ⟨_,e,h,m⟩ := ok
  cases h' : p.last <;> simp [promise,fires,h',witness] at h m <;> grind

theorem no_view_transfer {c p} (ok : Meets c p) (e : promise c p.reply = some .move) :
    p.last = .header := by
  obtain ⟨_,_,h,m⟩ := ok
  cases h' : p.last <;> simp [h',witness] at m <;> grind

-- First error is deterministic. Success quantifies over all alternatives,
-- including an uncalled declaration or any possible callback target.
def first {α : Type} (test : α → Option Issue) (xs : List α) := xs.findSome? test

theorem every {α : Type} (test : α → Option Issue) (xs : List α) :
    first test xs = none ↔ ∀ x ∈ xs, test x = none := by
  induction xs with
  | nil => simp [first]
  | cons a xs ih =>
    unfold first at *
    cases h : test a <;> simp [List.findSome?,h,ih]

structure Decl where
  claim : Claim
  paths : List Path
  noAlloc : Bool := false
  unused : Bool := false
  deriving Repr

def allocates (p : Path) := match p.last with | .fresh _ => true | _ => false

def validate (d : Decl) (referenced : Bool) : Option Issue :=
  if d.paths.isEmpty then some .missing
  else if d.unused && referenced then some .unused
  else if d.noAlloc && d.paths.any allocates then some .allocation
  else first (checkPath d.claim) d.paths

theorem declaration (d ref) : validate d ref = none ↔
    d.paths ≠ [] ∧ (d.unused = true → ref = false) ∧
    (d.noAlloc = true → ∀ p ∈ d.paths, allocates p = false) ∧
    ∀ p ∈ d.paths, Meets d.claim p := by
  simp [validate,branch,every,exact_path] <;> grind

def dispatch (required : Claim) (targets : List Decl) :=
  if targets.isEmpty then some Issue.missing
  else first (fun d => if d.claim = required then validate d true else some .signature) targets

theorem target {c ds} (ok : dispatch c ds = none) :
    ds ≠ [] ∧ ∀ d ∈ ds, d.claim = c ∧ ∀ p ∈ d.paths, Meets c p := by
  simp [dispatch,branch,every,declaration] at ok
  grind

-- All identifiers here are resolved allocation generations, not variable
-- names or addresses. An empty slot is required even on a potential failure.
structure Entry where
  ticket : Nat
  live : Bool
  whole : Bool
  pending : Bool
  empty : Bool
  other : List Nat
  loans : List Nat
  deriving Repr

def entry (c : Claim) (a : Entry) : Option Issue :=
  if c.input == .absent then none
  else if !a.live then some .lifetime
  else if (c.input == .consume || c.input == .take) && (!a.whole || a.pending) then some .whole
  else if (c.input == .exclusive || c.input == .take || c.input == .consume) &&
      (a.other ++ a.loans).contains a.ticket then some .conflict
  else if c.result == .slot && !a.empty then some .occupied
  else none

theorem exclusive {c a} (ok : entry c a = none) (p : c.input = .exclusive) :
    a.live = true ∧ a.ticket ∉ a.other ∧ a.ticket ∉ a.loans := by
  simp [entry,p] at ok
  grind

theorem handoff {c a} (ok : entry c a = none) (p : c.input = .take ∨ c.input = .consume) :
    a.live = true ∧ a.whole = true ∧ a.pending = false ∧
    a.ticket ∉ a.other ∧ a.ticket ∉ a.loans ∧ (c.result = .slot → a.empty = true) := by
  rcases p with h | h <;> simp [entry,h] at ok <;> grind

end ThorDuties
