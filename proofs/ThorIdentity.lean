/-
Type identities for a fixed reviewed target. A shape tree contains *all*
the type arguments and field names, even those that do not change size.
A type alias contributes no identity. A named distinct type does.
The atom table and reflected spellings come from the reader.
-/
namespace ThorIdentity

-- Only [$N] introduces a length. A reference in [N] or [N+1] uses
-- the resolved key of that binder. Compile-time arithmetic is exact.
inductive LengthExpr where
  | number (value : Int)
  | lookup (key : String)
  | pos (x : LengthExpr)
  | neg (x : LengthExpr)
  | add (x y : LengthExpr)
  | sub (x y : LengthExpr)
  | mul (x y : LengthExpr)
  deriving DecidableEq

def LengthExpr.keys : LengthExpr → List String
  | .number _ => []
  | .lookup k => [k]
  | .pos x | .neg x => x.keys
  | .add x y | .sub x y | .mul x y => x.keys ++ y.keys

inductive TypeTerm where
  | atom (spelling : String) (bytes alignment : Nat)
  | external (identity : String)
  | reference (identity : String)
  | promoted (ty : TypeTerm)
  | enumeration (base members : TypeTerm)
  | variable (binder : String)
  | alias (binder : String) (body : TypeTerm)
  | named (identity reflection : String) (body : TypeTerm)
  | specialization (params body : TypeTerm)
  | ordinal (value : Int)
  | interval (lo hi : Int)
  | indexed (domain element : TypeTerm)
  | inlineBuffer (capacity : Nat) (element : TypeTerm)
  | bits (domain storage : TypeTerm)
  | represented (mode : String) (alignment : Nat) (info members : TypeTerm)
  | tagged (members : TypeTerm)
  | sized (binder : String) (element : TypeTerm)
  | computed (length : LengthExpr) (element : TypeTerm)
  | fixed (count : Nat) (element : TypeTerm)
  | header (kind : String) (words : Nat) (args : TypeTerm)
  | structureOf (fields : TypeTerm)
  | field (name : String) (ty rest : TypeTerm)
  | empty
  deriving DecidableEq

structure Size where
  bytes : Nat
  alignment : Nat
  deriving DecidableEq

def round (x a : Nat) := (x + a - 1) / a * a

def place (cursor piece : Size) : Size :=
  ⟨round cursor.bytes piece.alignment + piece.bytes, max cursor.alignment piece.alignment⟩

def finish (cursor : Size) : Size :=
  ⟨round cursor.bytes cursor.alignment,cursor.alignment⟩

abbrev Env := String → Option TypeTerm

-- The reviewed project targets use a signed 64-bit native int.
def fitsLength (n : Nat) : Bool := decide (n < 2^63)

def LengthExpr.eval (env : Env) : LengthExpr → Option Int
  | .number n => some n
  | .lookup k => do
    let .ordinal (.ofNat n) ← env k | none
    guard (fitsLength n)
    return n
  | .pos x => x.eval env
  | .neg x => do return -(← x.eval env)
  | .add x y => do return (← x.eval env) + (← y.eval env)
  | .sub x y => do return (← x.eval env) - (← y.eval env)
  | .mul x y => do return (← x.eval env) * (← y.eval env)

def LengthExpr.count (env : Env) (x : LengthExpr) : Option Nat :=
  match x.eval env with
  | some (.ofNat n) => if fitsLength n then some n else none
  | _ => none

def canonical (env : Env) : TypeTerm → TypeTerm
  | .variable k => (env k).getD (.variable k)
  | .alias _ t => canonical env t
  | .promoted t => .promoted (canonical env t)
  | .named k r t => .named k r (canonical env t)
  | .specialization ps t => .specialization (canonical env ps) (canonical env t)
  | .indexed d t => .indexed (canonical env d) (canonical env t)
  | .inlineBuffer n t => .inlineBuffer n (canonical env t)
  | .bits d t => .bits (canonical env d) (canonical env t)
  | .represented k a i fs => .represented k a (canonical env i) (canonical env fs)
  | .tagged fs => .tagged (canonical env fs)
  | .sized k t =>
    match env k with
    | some (.ordinal (.ofNat n)) =>
      if fitsLength n then .fixed n (canonical env t) else .sized k (canonical env t)
    | _ => .sized k (canonical env t)
  | .computed x t =>
    match x.count env with
    | some n => .fixed n (canonical env t)
    | none => .computed x (canonical env t)
  | .fixed n t => .fixed n (canonical env t)
  | .header k n a => .header k n (canonical env a)
  | .enumeration b ms => .enumeration (canonical env b) (canonical env ms)
  | .structureOf fs => .structureOf (canonical env fs)
  | .field k t ts => .field k (canonical env t) (canonical env ts)
  | other => other

-- Index extent is the inclusive span, not the number of enum members.
-- In particular the two differ for an explicitly sparse index domain.
def ordinals : TypeTerm → Option (List Int)
  | .empty => some []
  | .field _ (.ordinal v) rest => (ordinals rest).map (v :: ·)
  | _ => none

def extent : TypeTerm → Option Nat
  | .interval lo hi => some (hi + 1 - lo).toNat
  | .named _ _ t | .alias _ t => extent t
  | .enumeration _ xs => do
    let values ← ordinals xs
    match values with
    | [] => return 0
    | v :: vs => return (vs.foldl max v + 1 - vs.foldl min v).toNat
  | _ => none

def pointerLike : TypeTerm → Bool
  | .named _ _ t | .alias _ t => pointerLike t
  | .atom n _ _ => ["rawptr","cstring","cstring16"].contains n
  | .header k _ _ => k == "PointerType" || k == "MultiPointerType" ||
    k.startsWith "proc/" || k.startsWith "fn/"
  | _ => false

def tagBytes (variants alignment : Nat) := min 8 (max alignment
    (if variants < 256 then 1 else if variants < 65536 then 2 else 4))

def tagSize (count : Nat) (payload : Size) : Size :=
  let n := tagBytes count payload.alignment
  finish ⟨round payload.bytes n + n,payload.alignment⟩

def defaultBits (n : Nat) : Option Size :=
  if n > 128 then none else
    let bytes := if n ≤ 8 then 1 else if n ≤ 16 then 2 else if n ≤ 32 then 4 else if n ≤ 64 then 8 else 16
    some ⟨bytes,bytes⟩

-- Bit offsets are in declaration order. Element names and types are
-- retained alongside the widths, independently of the storage width.
def bitTotal : TypeTerm → TypeTerm → Option Nat
  | .empty, .empty => some 0
  | .field x (.ordinal n) ns, .field y _ rest => do
    guard (x == y && n > 0)
    return n.toNat + (← bitTotal ns rest)
  | _,_ => none

mutual
-- In a field list the cursor is unrounded between fields. Each nested
-- aggregate receives its own cursor and its own trailing padding.
def measureCanonical (word : Nat) : TypeTerm → Size → Option Size
  | .reference _, _ | .external _, _ | .variable _, _ => none
  | .atom _ w a, cursor => if a = 0 then none else some (place cursor ⟨w,a⟩)
  | .promoted t, c | .enumeration t _, c | .alias _ t, c | .named _ _ t, c | .specialization _ t, c => measureCanonical word t c
  | .header _ n _, c => some (place c ⟨n*word,word⟩)
  | .ordinal _, _ | .interval .., _ | .sized .., _ | .computed .., _ => none
  | .indexed domain t, c => do
    let n ← extent domain
    let cell ← measureCanonical word t ⟨0,1⟩
    return place c ⟨n*cell.bytes,cell.alignment⟩
  | .inlineBuffer n t, c => do
    let cell ← measureCanonical word t ⟨0,1⟩
    return place c (finish (place ⟨n*cell.bytes,cell.alignment⟩ ⟨word,word⟩))
  | .bits domain storage, c => do
    let n ← extent domain
    let sz ← if storage == .empty then defaultBits n else measureCanonical word storage ⟨0,1⟩
    guard (n ≤ 8 * sz.bytes)
    return place c sz
  | .represented k a info fs, c => do
    guard (a == 0 || [1,2,4,8,16].contains a)
    let sz ← match k, info with
      | "packed", .empty => packedSize word fs
      | "raw_union", .empty => (overlay word fs).map Prod.snd
      | "aligned", .empty => measureCanonical word fs ⟨0,1⟩
      | "bit_field", .field "storage" base widths => do
        let size ← measureCanonical word base ⟨0,1⟩
        let total ← bitTotal widths fs
        guard (total ≤ 8 * size.bytes && a == 0)
        return size
      | _,_ => none
    return place c (finish ⟨sz.bytes, if a == 0 then sz.alignment else a⟩)
  | .tagged fs, c => do
    let (count,sz) ← overlay word fs
    let noTag := match fs with
      | .field _ t .empty => pointerLike t
      | .empty => true
      | _ => false
    return place c (if noTag then sz else tagSize count sz)
  | .fixed n t, c => do
    let cell ← measureCanonical word t ⟨0,1⟩
    guard (fitsLength n && fitsLength (n*cell.bytes))
    return place c ⟨n*cell.bytes,cell.alignment⟩
  | .structureOf fs, c => do
    let fields ← measureCanonical word fs ⟨0,1⟩
    return place c (finish fields)
  | .field _ t ts, c => do
    let next ← measureCanonical word t c
    measureCanonical word ts next
  | .empty, c => some c

def packedSize (word : Nat) : TypeTerm → Option Size
  | .empty => some ⟨0,1⟩
  | .field _ t ts => do
    let cell ← measureCanonical word t ⟨0,1⟩
    let rest ← packedSize word ts
    return ⟨cell.bytes + rest.bytes,1⟩
  | _ => none

def overlay (word : Nat) : TypeTerm → Option (Nat × Size)
  | .empty => some (0, ⟨0,1⟩)
  | .field _ t ts => do
    let sz ← measureCanonical word t ⟨0,1⟩
    let (n,rest) ← overlay word ts
    return (n+1,⟨max sz.bytes rest.bytes,max sz.alignment rest.alignment⟩)
  | _ => none
end

-- Remove aliases before classifying a singleton union, enum domain
-- or bit set storage. An alias at any depth must be transparent.
def measure (word : Nat) (t : TypeTerm) := measureCanonical word (canonical (fun _ => none) t)

-- A length argument is a natural number. A type argument (even an
-- array type) or a negative ordinal must never supply a fixed extent.
theorem sized_actual (env : Env) (k : String) (elem t : TypeTerm) (n : Nat) :
    canonical env (.sized k elem) = .fixed n t ↔
      env k = some (.ordinal (.ofNat n)) ∧ fitsLength n = true ∧ canonical env elem = t := by
  simp only [canonical]
  split
  · split <;> simp_all <;> grind
  · simp_all

theorem computed_actual (env : Env) (x : LengthExpr) (elem t : TypeTerm) (n : Nat) :
    canonical env (.computed x elem) = .fixed n t ↔
      x.count env = some n ∧ canonical env elem = t := by
  simp only [canonical]
  cases h : x.count env <;> simp

theorem count_exact (env : Env) (x : LengthExpr) (n : Nat) :
    x.count env = some n ↔ x.eval env = some (.ofNat n) ∧ fitsLength n = true := by
  cases h : x.eval env with
  | none => simp [LengthExpr.count,h]
  | some i =>
    cases i with
    | negSucc k => simp [LengthExpr.count,h]
    | ofNat k =>
      by_cases hk : k = n
      · subst k; simp [LengthExpr.count,h]
      · simp [LengthExpr.count,h,hk]; omega

-- Changing unrelated bindings, including a different procedure's
-- same-spelled length, cannot affect an instantiation.
theorem length_local (a b : Env) (x : LengthExpr)
    (h : ∀ k ∈ x.keys, a k = b k) : x.eval a = x.eval b := by
  induction x with
  | number => rfl
  | lookup k => simp only [LengthExpr.eval, h k (by simp [LengthExpr.keys])]
  | pos _ ih | neg _ ih => simp only [LengthExpr.eval, ih h]
  | add _ _ l r | sub _ _ l r | mul _ _ l r =>
    have left := l (fun k m => h k (List.mem_append_left _ m))
    have right := r (fun k m => h k (List.mem_append_right _ m))
    simp only [LengthExpr.eval,left,right]

-- An unavailable operand stays unavailable even when multiplied by zero.
theorem length_needs_binding (env : Env) (x : LengthExpr) (k : String)
    (used : k ∈ x.keys) (missing : env k = none) : x.eval env = none := by
  induction x with
  | number => simp [LengthExpr.keys] at used
  | lookup key =>
    simp [LengthExpr.keys] at used
    subst key
    simp [LengthExpr.eval,missing]
  | pos _ ih | neg _ ih => simp [LengthExpr.eval,ih used]
  | add x _ l r | sub x _ l r | mul x _ l r =>
    rcases List.mem_append.mp used with m | m
    · simp [LengthExpr.eval,l m]
    · cases h : x.eval env <;> simp [LengthExpr.eval,h,r m]

theorem canonical_once (t : TypeTerm) :
    canonical (fun _ => none) (canonical (fun _ => none) t) = canonical (fun _ => none) t := by
  induction t <;> simp_all [canonical]
  split <;> simp_all [canonical]

def layout (word : Nat) (t : TypeTerm) := measure word t ⟨0,1⟩

theorem no_open_layout (word : Nat) (x : LengthExpr) (elem : TypeTerm)
    (h : x.count (fun _ => none) = none) :
    layout word (.computed x elem) = none := by
  simp [layout,measure,canonical,h,measureCanonical]

def equal (envL envR : Env) (l r : TypeTerm) : Bool :=
  decide (canonical envL l = canonical envR r)

theorem preserved (el er : Env) (l r : TypeTerm) (h : equal el er l r = true)
    (word : Nat) :
    layout word (canonical el l) = layout word (canonical er r) := by
  simp [equal] at h
  rw [h]

theorem aliases (el er : Env) (k : String) (t r : TypeTerm) :
    equal el er (.alias k t) r = equal el er t r := by rfl

theorem nominal (el er : Env) (a b r s : String) (t u : TypeTerm)
    (h : equal el er (.named a r t) (.named b s u) = true) :
    a = b ∧ r = s ∧ canonical el t = canonical er u := by
  simpa [equal,canonical] using h

theorem specialize (el er : Env) (name : String) (t u : TypeTerm)
    (h : el name = some t) :
    equal el er (.variable name) u = true ↔ t = canonical er u := by
  simp [equal,canonical,h]

theorem index_identity (el er : Env) (d e t u : TypeTerm)
    (h : equal el er (.indexed d t) (.indexed e u) = true) :
    canonical el d = canonical er e ∧ canonical el t = canonical er u := by
  simpa [equal,canonical] using h

theorem capacity_identity (el er : Env) (n m : Nat) (t u : TypeTerm)
    (h : equal el er (.inlineBuffer n t) (.inlineBuffer m u) = true) :
    n = m ∧ canonical el t = canonical er u := by
  simpa [equal,canonical] using h

theorem field_names (el er : Env) (a b : String) (t u ts us : TypeTerm)
    (h : equal el er (.field a t ts) (.field b u us) = true) :
    a = b ∧ canonical el t = canonical er u ∧ canonical el ts = canonical er us := by
  simpa [equal,canonical] using h

-- Indirection has a fixed header. A recursive nominal reference
-- supplies identity and cannot supply a guessed inline representation.
theorem recursive_header (word n : Nat) (k a b : String) :
    layout word (.reference a) = none ∧
    layout word (.header k n (.reference a)) = layout word (.header k n (.reference b)) ∧
    (equal (fun _ => none) (fun _ => none) (.header k n (.reference a))
      (.header k n (.reference b)) = true ↔ a = b) := by
  simp [layout,measure,measureCanonical,equal,canonical]

-- A guarded back edge carries the actual arguments even when the two
-- instantiated records would have indistinguishable native layouts.
theorem recursive_instance (word n : Nat) (k a b : String) (x y : TypeTerm) (l r : Env) :
    layout word (.specialization x (.reference a)) = none ∧
    layout word (.header k n (.specialization x (.reference a))) =
      layout word (.header k n (.specialization y (.reference b))) ∧
    (equal l r (.header k n (.specialization x (.reference a)))
      (.header k n (.specialization y (.reference b))) = true ↔
      canonical l x = canonical r y ∧ a = b) := by
  simp [layout,measure,measureCanonical,equal,canonical]

theorem representation_identity (l r : Env) (m n : String) (a b : Nat) (i j fs gs : TypeTerm)
    (ok : equal l r (.represented m a i fs) (.represented n b j gs) = true) :
    m = n ∧ a = b ∧ canonical l i = canonical r j ∧ canonical l fs = canonical r gs := by
  simpa [equal,canonical] using ok

theorem packed_step (word : Nat) (x : String) (t ts : TypeTerm) (u v : Size)
    (first : measureCanonical word t ⟨0,1⟩ = some u) (rest : packedSize word ts = some v) :
    packedSize word (.field x t ts) = some ⟨u.bytes + v.bytes,1⟩ := by
  simp [packedSize, first, rest]

theorem promotion (word : Nat) (t : TypeTerm) :
    layout word (.promoted t) = layout word t ∧
    equal (fun _ => none) (fun _ => none) (.promoted t) (.promoted t) = true := by
  simp [equal,layout,measure,measureCanonical,canonical]

theorem empty_aliases (word : Nat) (t : TypeTerm) :
    ∀ cursor, measure word (canonical (fun _ => none) t) cursor = measure word t cursor := by
  simp [measure,canonical_once]

-- Only a checked outer fn declaration crosses this boundary. A nested
-- callback permission cannot be silently weakened by the projection.
def eraseOuter : TypeTerm → TypeTerm
  | .header k 1 args => .header (if k.startsWith "fn/" then "proc/" ++ (k.drop 3).toString else k) 1 args
  | t => t

theorem outer_layout (word : Nat) (k : String) (args : TypeTerm) :
    layout word (eraseOuter (.header k 1 args)) = layout word (.header k 1 args) := by
  simp [layout,eraseOuter,measure,measureCanonical,canonical]

theorem outer_parameters (env : Env) (k name : String) (args target : TypeTerm)
    (h : equal env env (eraseOuter (.header k 1 args)) (.header name 1 target) = true) :
    canonical env args = canonical env target := by
  simp [equal,canonical,eraseOuter] at h
  exact h.2


-- A promoted field is a path, not just the name of the final slot.
-- A missing representation does not represent an empty candidate set.
def memberFields : TypeTerm → Option (List (String × TypeTerm))
  | .empty => some []
  | .field name t rest => (memberFields rest).map ((name,t) :: ·)
  | _ => none

def record : TypeTerm → Option TypeTerm
  | .named _ _ t | .specialization _ t | .alias _ t => record t
  | .represented _ _ _ fields | .structureOf fields => some fields
  | _ => none

def fieldsAt (name : String) (direct : Bool) :
    Nat → TypeTerm → Option (List (List String × TypeTerm))
  | 0, _ => none
  | fuel+1, root => do
    let root := match root with
      | .header "PointerType" 1 t => t
      | t => t
    let fs ← memberFields (← record root)
    let found := fs.filterMap fun (label,t) =>
      if label == name then some ([label],match t with | .promoted p => p | _ => t) else none
    if direct || !found.isEmpty then return found
    let promoted ← fs.mapM fun (label,t) => do
      match t with
      | .promoted ty =>
        let xs ← fieldsAt name false fuel ty
        return xs.map fun (route,v) => (label::route,v)
      | _ => return []
    return promoted.flatten

def fieldProof (root : TypeTerm) (name : String) (direct : Bool)
    (fuel : Nat) (route : List String) (ty : TypeTerm) : Bool :=
  decide (fieldsAt name direct fuel root = some [(route,ty)])

theorem unique_field (r : TypeTerm) (n : String) (d : Bool) (fuel : Nat)
    (a b : List String) (s t : TypeTerm)
    (left : fieldProof r n d fuel a s) (right : fieldProof r n d fuel b t) :
    a = b ∧ s = t := by
  simp only [fieldProof,decide_eq_true_eq] at left right
  rw [left] at right
  simpa using right

end ThorIdentity
