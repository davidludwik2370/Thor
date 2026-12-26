import ThorSemantics

/- Local translation validation. The source and target readers assign the same
   site number to the same operand syntax and binding. Interpret those sites by
   *arbitrary* actions, even ones that stop or change the world. No evaluation
   of an operand is implicit in a type witness or in a private register read. -/
namespace ThorTranslation
open ThorSemantics

structure Inputs where
  integer : Nat → Action Int
  buffer : Nat → Action View

inductive Result where
  | flag (value : Bool)
  | arm (number : Nat)
  | scalar (value : Int)
  | place (root position : Nat)
  | view (value : View)

inductive Rel where
  | lt | le | gt | ge | ne | eq
  deriving DecidableEq

-- Logical relations in the source. Equality denotes an ordinary alternative.
def holds (r : Rel) (x b : Int) : Prop :=
  match r with
  | .lt => x < b
  | .le => x ≤ b
  | .gt => b < x
  | .ge => b ≤ x
  | .ne => x ≠ b
  | .eq => x = b

instance (r : Rel) (x b : Int) : Decidable (holds r x b) := by
  cases r <;> unfold holds <;> infer_instance

-- Native comparison and the effects of a tagless switch.
def compareInt (r : Rel) (x b : Int) : Bool :=
  match r with
  | .lt => decide (x < b)
  | .le => decide (x ≤ b)
  | .gt => decide (x > b)
  | .ge => decide (x ≥ b)
  | .ne => x != b
  | .eq => x == b

theorem comparison (r : Rel) (a b : Int) :
    compareInt r a b = true ↔ holds r a b := by
  cases r <;> simp [compareInt, holds]

-- The selector is evaluated once, before any bound. A group of alternatives
-- has the same arm number. Arm zero may represent ordinary fallthrough.
abbrev Case := Rel × Nat × Nat

def first (i : Inputs) (x : Int) (fallback : Nat) : List Case → Action Result
  | [] => done (.arm fallback)
  | (op,b,k)::rest => ThorSemantics.bind (i.integer b) fun y =>
    if holds op x y then done (.arm k) else first i x fallback rest

def branches (i : Inputs) (saved : Int) (fallback : Nat) : List Case → Action Result
  | [] => done (.arm fallback)
  | (op,b,k)::rest =>
    let test := ThorSemantics.bind (i.integer b) fun y => done (compareInt op saved y)
    choose test (done (.arm k)) (branches i saved fallback rest)

theorem first_match (i : Inputs) (x : Int) (k : Nat) (cases : List Case) :
    branches i x k cases = first i x k cases := by
  induction cases with
  | nil => rfl
  | cons c rest ih =>
    obtain ⟨op,b,n⟩ := c
    funext s
    simp only [branches, first, ih, choose, ThorSemantics.bind]
    rcases h : i.integer b s with ⟨r,t⟩
    cases r <;> simp [done, comparison]

def inside (closed neg : Bool) (x lo hi : Int) : Bool :=
  decide ((lo ≤ x ∧ (if closed then x ≤ hi else x < hi)) ↔ neg = false)

def predicate (upper : Rel) (neg : Bool) (x lo hi : Int) : Bool :=
  let val := compareInt .ge x lo && compareInt upper x hi
  if neg then !val else val

def upperOp (closed : Bool) : Rel := if closed then .le else .lt

theorem endpoints (closed neg : Bool) (x lo hi : Int) :
    predicate (upperOp closed) neg x lo hi = inside closed neg x lo hi := by
  apply Bool.eq_iff_iff.mpr
  cases closed <;> cases neg <;> simp [predicate,upperOp,inside,compareInt]

-- Source uses the three operands unconditionally once reached. The target
-- stores each evaluated value before combining its two comparisons.
def rangeOp (i : Inputs) (x a b : Nat) (f : Int → Int → Int → Bool) : Action Result :=
  ThorSemantics.bind (i.integer x) fun v =>
    ThorSemantics.bind (i.integer a) fun lo =>
      ThorSemantics.bind (i.integer b) fun hi => done (.flag (f v lo hi))

-- Prove the widening step for *all* signed i128 inputs, including min(i128).
-- Length is a nonnegative signed native int. No absolute value of min(i128)
-- is computed by the runtime.
def widen (n : Nat) (x : Int) := if x < 0 then (n : Int) + x else x

theorem widened_fits (n : Nat) (x : Int) (len : n < 2^127)
    (lo : -(2^127) ≤ x) (hi : x < 2^127) :
    -(2^127) ≤ widen n x ∧ widen n x < 2^127 := by
  unfold widen
  split <;> omega

theorem narrow_checked (n width : Nat) (x : Int)
    (fits : n < 2^width) (ok : 0 ≤ widen n x ∧ widen n x ≤ n) :
    (widen n x).toNat % 2^width = (widen n x).toNat ∧
    ((widen n x).toNat : Int) = widen n x := by
  exact ⟨Nat.mod_eq_of_lt (by omega), by omega⟩

-- The runtime guard is inclusive at length. The final native subscript
-- has a stricter check than the high endpoint of a view.
def outside (length : Nat) (j : Int) : Bool := decide (j < 0 ∨ j > length)

theorem unsigned (n x : Nat) :
    widen n x = x ∧ (outside n x = true ↔ n < x) := by
  simp [widen, outside]
  omega

theorem element_guard (n : Nat) (j : Int) :
    (outside n j = true ∨ j.toNat ≥ n) ↔ ¬(0 ≤ j ∧ j < n) := by
  simp only [outside, decide_eq_true_eq]
  omega

-- The native subscript takes a *normalized* index. A negative result must
-- never be sent through from-the-end interpretation a second time.
def nativeLocation (v : View) (j : Int) (write : Bool) : Action Nat := fun s =>
  if !s.heap.alive v.header.root then (.error .invalid,s)
  else if write && !v.writable then (.error .rejected,s)
  else if outside v.size j ∨ j.toNat ≥ v.size then (.error .trap,s)
  else if v.base + j.toNat < (contents s v.header).length then (.ok (v.base+j.toNat),s)
  else (.error .invalid,s)

theorem location (v : View) (x : Int) (write : Bool) :
    nativeLocation v (widen v.size x) write = locate v x write := by
  funext s
  simp only [nativeLocation, locate, show widen = offset from rfl, element_guard, ite_not]

def useLocation (write : Bool) (v : View) (j : Nat) : Action Result :=
  if write then done (.place v.header.root j) else fun s =>
    match (contents s v.header)[j]? with
    | some n => (.ok (.scalar n),s)
    | none => (.error .invalid,s)

def nativeSlice (v : View) (l r : Int) : Action View :=
  if outside v.size l ∨ outside v.size r ∨ r.toNat < l.toNat then stop .trap
  else done ⟨v.header.loan,v.base+l.toNat,r.toNat-l.toNat,v.writable⟩

theorem slicing (v : View) (a b : Int) :
    nativeSlice v (widen v.size a) (widen v.size b) = project v a b := by
  simp only [nativeSlice, project, show widen = offset from rfl, outside, decide_eq_true_eq]
  generalize offset v.size a = l
  generalize offset v.size b = r
  split <;> split
  · omega
  · rfl
  · rw [show r.toNat - l.toNat = (r-l).toNat by omega]
  · omega

def endpoint (i : Inputs) (defaultValue : Int) : Option Nat → Action Int
  | none => done defaultValue
  | some n => i.integer n

def sliceOp (i : Inputs) (base : Nat) (a b : Option Nat)
    (f : View → Int → Int → Action View) : Action Result :=
  ThorSemantics.bind (i.buffer base) fun v =>
    ThorSemantics.bind (endpoint i 0 a) fun l =>
      ThorSemantics.bind (endpoint i v.size b) fun r =>
        ThorSemantics.bind (f v l r) fun w => done (.view w)

-- The two readers distinguish control, operand sites and literal constants.
-- None stands for an omitted endpoint. A folded subscript is admitted only
-- for a constant index into a statically sized array.
inductive Source where
  | interval (closed neg : Bool) (x a b : Nat)
  | constant (closed neg : Bool) (x a b : Int)
  | selection (selector : Nat) (cases : List Case) (fallback : Nat)
  | element (write : Bool) (base index : Nat)
  | fixed (write : Bool) (base length : Nat) (index : Int)
  | slice (base : Nat) (lo hi : Option Nat)

inductive Target where
  | saved (neg : Bool) (x a b : Nat) (lower upper : Rel)
  | literal (neg : Bool) (x a b : Int) (lower upper : Rel)
  | dispatch (selector : Nat) (cases : List Case) (fallback : Nat)
  | subscript (write : Bool) (base index : Nat)
  | direct (write : Bool) (base length : Nat) (index : Int)
  | section (base : Nat) (lo hi : Option Nat)
  deriving DecidableEq

def lower : Source → Target
  | .interval closed neg x a b => .saved neg x a b .ge (upperOp closed)
  | .constant closed neg x a b => .literal neg x a b .ge (upperOp closed)
  | .selection x cs k => .dispatch x cs k
  | .element w v x => .subscript w v x
  | .fixed w v n x => .direct w v n (offset n x)
  | .slice v a b => .section v a b

def access (i : Inputs) (w : Bool) (v x : Nat)
    (position : View → Int → Bool → Action Nat) : Action Result :=
  ThorSemantics.bind (i.buffer v) fun buf =>
    ThorSemantics.bind (i.integer x) fun idx =>
      ThorSemantics.bind (position buf idx w) (useLocation w buf)

def source (i : Inputs) : Source → Action Result
  | .interval c neg x a b => rangeOp i x a b (inside c neg)
  | .constant c neg x a b => done (.flag (inside c neg x a b))
  | .selection x cs k => ThorSemantics.bind (i.integer x) fun v => first i v k cs
  | .element w v x => access i w v x locate
  | .fixed w v n x => ThorSemantics.bind (i.buffer v) fun buf =>
      if buf.size = n then ThorSemantics.bind (locate buf x w) (useLocation w buf)
      else stop .rejected
  | .slice v a b => sliceOp i v a b project

def comparisons (low high : Rel) (neg : Bool) (x a b : Int) : Bool :=
  let value := compareInt low x a && compareInt high x b
  if neg then !value else value

-- Helper-local registers are immutable, invisible to operands and discarded
-- on any exit. The second initializer may consult the saved first value.
def capture (a : Action α) (b : α → Action β) : Action (α × β) :=
  ThorSemantics.bind a fun x =>
    ThorSemantics.bind (b x) fun y => done (x,y)

theorem registers (a : Action α) (b : α → Action β) (use : α × β → Action γ) :
    ThorSemantics.bind (capture a b) use =
    ThorSemantics.bind a (fun x => ThorSemantics.bind (b x) fun y => use (x,y)) := by
  unfold capture
  rw [funext (associate _ _ _)]
  congr 1
  funext x
  rw [funext (associate _ _ _)]
  rfl

def target (i : Inputs) : Target → Action Result
  | .saved neg x a b low high =>
      let args := capture (i.integer x) fun _ => capture (i.integer a) fun _ => i.integer b
      ThorSemantics.bind args fun (v,l,r) => done (.flag (comparisons low high neg v l r))
  | .literal neg x a b low high => done (.flag (comparisons low high neg x a b))
  | .dispatch x cs k => ThorSemantics.bind (i.integer x) fun v => branches i v k cs
  | .subscript w v x =>
      ThorSemantics.bind (capture (i.buffer v) fun _ => i.integer x) fun (buf,idx) =>
        ThorSemantics.bind (nativeLocation buf (widen buf.size idx) w) (useLocation w buf)
  | .direct w v n j => ThorSemantics.bind (i.buffer v) fun buf =>
      if buf.size = n then ThorSemantics.bind (nativeLocation buf j w) (useLocation w buf)
      else stop .rejected
  | .section v a b =>
      let args := capture (i.buffer v) fun buf =>
        capture (endpoint i 0 a) fun _ => endpoint i buf.size b
      ThorSemantics.bind args fun (buf,l,r) =>
        ThorSemantics.bind (nativeSlice buf (widen buf.size l) (widen buf.size r))
          fun result => done (.view result)

theorem preserves (i : Inputs) (src : Source) : target i (lower src) = source i src := by
  have pred : ∀ c neg, comparisons .ge (upperOp c) neg = inside c neg :=
    fun c neg => funext fun x => funext fun a => funext fun b => endpoints c neg x a b
  cases src with
  | interval | constant => simp only [target, lower, source, pred, registers, rangeOp]
  | selection x cs k => simp only [target, lower, source, first_match]
  | element w v x =>
    simp only [target, lower, source, registers, access, location]
  | fixed w v n x =>
    simp only [target, lower, source]
    congr 1
    funext b
    split
    · rename_i length
      rw [← length]
      exact congrArg (fun op => ThorSemantics.bind op (useLocation w b)) (location b x w)
    · rfl
  | slice v a b =>
    simp only [target, lower, source, registers, sliceOp, slicing]

private theorem reassoc (a : Action α) (b : α → Action β) (c : β → Action γ) :
    ThorSemantics.bind (ThorSemantics.bind a b) c =
    ThorSemantics.bind a (fun v => ThorSemantics.bind (b v) c) :=
  funext (associate a b c)

-- Connect the selected element and returned address to the common storage
-- model. In particular a saved header does not save old element contents.
theorem reading (i : Inputs) (v x : Nat) :
    target i (.subscript false v x) =
    ThorSemantics.bind (index (i.buffer v) (i.integer x)) (fun n => done (.scalar n)) := by
  rw [show Target.subscript false v x = lower (.element false v x) from rfl, preserves]
  simp only [source, access, index, readAt, reassoc]
  congr 1
  funext b
  congr 1
  funext k
  congr 1
  funext j s
  cases h : (contents s b.header)[j]? <;> simp [useLocation, ThorSemantics.bind, done, h]

def store (n : Int) : Result → Cmd
  | .place root j => fun s =>
    let xs := (s.cells.lookup root).getD []
    (.ok (), {s with cells := (root,xs.set j n)::s.cells})
  | _ => stop .rejected

theorem writing (i : Inputs) (v x : Nat) (n : Int) :
    ThorSemantics.bind (target i (.subscript true v x)) (store n) =
    ThorSemantics.bind (i.buffer v) (fun b =>
      ThorSemantics.bind (i.integer x) fun j => writeAt b j n) := by
  rw [show Target.subscript true v x = lower (.element true v x) from rfl, preserves]
  simp only [source, access, writeAt, reassoc]
  rfl

def accepts (s : Source) (t : Target) := decide (lower s = t)

-- These are the conclusions replayed for actual normalized sites. Arbitrary
-- use contexts include writing at the returned address and running a selected
-- arm. The outer guard and pending cleanup can also fail or change storage.
theorem validated (s : Source) (t : Target) (ok : accepts s t) :
    ∀ i, target i t = source i s := by
  have eq : lower s = t := of_decide_eq_true ok
  subst t
  exact fun i => preserves i s

def surrounding (operation : Action Result) (guard : Action Bool)
    (use : Result → Cmd) (other cleanup : Cmd) :=
  scope (choose guard (ThorSemantics.bind operation use) other) cleanup

theorem composed (s : Source) (t : Target) (ok : accepts s t) (i : Inputs)
    (guard : Action Bool) (use : Result → Cmd) (other cleanup : Cmd) :
    surrounding (target i t) guard use other cleanup =
    surrounding (source i s) guard use other cleanup := by
  rw [validated s t ok i]

-- Compose any finite number of validated sites. Inner sites can supply the
-- integer or buffer actions of an outer one, including in an unchosen arm.
inductive Related : {α : Type} → Action α → Action α → Prop where
  | unchanged (op : Action α) : Related op op
  | site (s : Source) (t : Target) (ok : accepts s t) (i j : Inputs)
      (ints : ∀ n, Related (i.integer n) (j.integer n))
      (views : ∀ n, Related (i.buffer n) (j.buffer n)) :
      Related (source i s) (target j t)
  | next (a b : Action α) (f g : α → Action β)
      (op : Related a b) (use : ∀ v, Related (f v) (g v)) :
      Related (ThorSemantics.bind a f) (ThorSemantics.bind b g)
  | branch (c d : Action Bool) (a b x y : Action α)
      (guard : Related c d) (yes : Related a x) (no : Related b y) :
      Related (choose c a b) (choose d x y)
  | cleanup (a b f g : Cmd) (body : Related a b) (exit : Related f g) :
      Related (scope a f) (scope b g)

theorem nested {a b : Action α} (p : Related a b) : b = a := by
  induction p with
  | unchanged => rfl
  | site s t ok i j _ _ ints views =>
    have eq : j = i := by
      cases i
      cases j
      congr 1
      · exact funext ints
      · exact funext views
    rw [eq, validated s t ok i]
  | next _ _ _ _ _ _ op use => rw [op, funext use]
  | branch _ _ _ _ _ _ _ _ _ guard yes no => rw [guard, yes, no]
  | cleanup _ _ _ _ _ _ body exit => rw [body, exit]

-- Related evaluations may introduce private scalar temporaries. Each operand
-- is responsible for preserving the relation, even on an abrupt exit.
def Operands (visible : List Nat) (a b : Inputs) : Prop :=
  (∀ x, Sim (Agree visible) (a.integer x) (b.integer x)) ∧
  (∀ x, Sim (Agree visible) (a.buffer x) (b.buffer x))

theorem pure_action (visible : List Nat) (x : α) :
    Sim (Agree visible) (done x) (done x) := fun _ _ h => ⟨rfl,h⟩

theorem bound_action (visible : List Nat) (v : View) (x : Int) (w : Bool) :
    Sim (Agree visible) (locate v x w) (locate v x w) := by
  intro s t h
  have e := h.2.1
  have c := h.2.2.1
  simp only [locate, contents, e, c]
  by_cases live : (!t.heap.alive v.header.root) = true
  · simp only [live, ↓reduceIte]; exact ⟨trivial,h⟩
  by_cases perm : (w && !v.writable) = true
  · simp only [live, perm, ↓reduceIte]; exact ⟨rfl,h⟩
  by_cases bounds : 0 ≤ offset v.size x ∧ offset v.size x < (v.size : Int)
  · by_cases fits : v.base + (offset v.size x).toNat < ((List.lookup v.header.root t.cells).getD []).length <;>
      simp only [live, perm, bounds, fits, ↓reduceIte] <;> exact ⟨rfl,h⟩
  · simp only [live, perm, bounds, ↓reduceIte]; exact ⟨rfl,h⟩

theorem use_action (visible : List Nat) (w : Bool) (v : View) (j : Nat) :
    Sim (Agree visible) (useLocation w v j) (useLocation w v j) := by
  cases w
  · intro s t h
    simp only [useLocation, contents, h.2.2.1, Bool.false_eq_true, ↓reduceIte]
    split <;> exact ⟨rfl,h⟩
  · exact pure_action visible _

theorem arms_action {visible : List Nat} {a b : Inputs} (args : Operands visible a b)
    (x : Int) (fallback : Nat) (cs : List Case) :
    Sim (Agree visible) (first a x fallback cs) (first b x fallback cs) := by
  induction cs with
  | nil => exact pure_action visible _
  | cons entry rest ih =>
    obtain ⟨op,y,k⟩ := entry
    simp only [first]
    apply sim_bind (args.1 y)
    intro value
    split
    · exact pure_action visible _
    · exact ih

theorem endpoints_action {visible : List Nat} {a b : Inputs} (args : Operands visible a b)
    (n : Int) (site : Option Nat) :
    Sim (Agree visible) (endpoint a n site) (endpoint b n site) := by
  cases site with
  | none => exact pure_action visible _
  | some k => exact args.1 k

-- One induction over the source forms suffices: validation supplies the
-- equality on the target world. Capture order, effects on the current heap,
-- exceptions and the difference between a place and a read all matter here.
theorem validated_sim {visible : List Nat} {a b : Inputs} (args : Operands visible a b)
    (s : Source) (t : Target) (ok : accepts s t) :
    Sim (Agree visible) (source a s) (target b t) := by
  rw [validated s t ok b]
  cases s with
  | interval closed neg x l r =>
    exact sim_bind (args.1 x) fun _ => sim_bind (args.1 l) fun _ =>
      sim_bind (args.1 r) fun _ => pure_action visible _
  | constant _ _ _ _ _ => exact pure_action visible _
  | selection x cs k =>
    exact sim_bind (args.1 x) fun v => arms_action args v k cs
  | element w base idx =>
    exact sim_bind (args.2 base) fun v => sim_bind (args.1 idx) fun i =>
      sim_bind (bound_action visible v i w) (use_action visible w v)
  | fixed w base n i =>
    simp only [source]
    apply sim_bind (args.2 base)
    intro v
    split
    · exact sim_bind (bound_action visible v i w) (use_action visible w v)
    · exact fun _ _ h => ⟨rfl,h⟩
  | slice base l r =>
    simp only [source, sliceOp]
    apply sim_bind (args.2 base)
    intro v
    apply sim_bind (endpoints_action args 0 l)
    intro lo
    apply sim_bind (endpoints_action args v.size r)
    intro hi
    simp only [project]
    split
    · apply sim_bind (pure_action visible _)
      exact fun _ => pure_action visible _
    · exact fun _ _ h => ⟨rfl,h⟩

theorem composed_sim {visible : List Nat} {a b : Inputs} (args : Operands visible a b)
    (s : Source) (t : Target) (ok : accepts s t)
    {g g' : Action Bool} {use use' : Result → Cmd} {other other' clean clean' : Cmd}
    (guard : Sim (Agree visible) g g') (chosen : ∀ r, Sim (Agree visible) (use r) (use' r))
    (skipped : Sim (Agree visible) other other') (exit : Sim (Agree visible) clean clean') :
    Sim (Agree visible) (surrounding (source a s) g use other clean)
                        (surrounding (target b t) g' use' other' clean') := by
  apply sim_scope _ exit
  apply sim_bind guard
  intro take
  cases take
  · exact skipped
  · exact sim_bind (validated_sim args s t ok) chosen

end ThorTranslation
