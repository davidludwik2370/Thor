import ThorRegionExit

/- A switch captures its value once. Its tests are effectful. The
   default has a lexical position for fallthrough but is only selected
   automatically after all ordinary alternatives have missed. -/
namespace ThorRegionSwitch
open ThorRegionExit
open ThorCompositionPilot (World)
open ThorTyped (Site)
open ThorExpressions (Value Pack Out bit truth)
open ThorAssignments (Destination Saved mapDest)
variable {E F : Type}

abbrev Eval (E : Type) := E → World → Out World
structure Pattern (E : Type) where
  op : ThorExpressionOps.Op
  rhs : E

-- Empty row = default. The resolved operator includes the selector as
-- its first argument. In a subjectless switch the selector is true.
abbrev Rows (E : Type) := List (List (Pattern E))

def test (b : Bool) (env : Env) (ev : Eval E) (v : Value)
    (t : Pattern E) (yes no : Run) : Run := fun w =>
  bindOut b env (ev t.rhs w) fun args u =>
    let op := ThorExpressionOps.engine World b env.cfg.word env.lib
    bindOut b env (op.run t.op (v::args) u) fun xs z =>
      if truth xs then yes z else no z

def alternatives (env : Env) (ev : Eval E) (v : Value) (yes no : Run) :
    List (Pattern E) → Run
  | [] => no
  | x::xs => test false env ev v x yes (alternatives env ev v yes no xs)

def fallback (hit : Nat → Run) (miss : Run) : Option Nat → Run
  | none => miss
  | some k => hit k

def scan (env : Env) (ev : Eval E) (v : Value) (hit : Nat → Run) (miss : Run) :
    Rows E → Nat → Option Nat → Run
  | [],_,d => fallback hit miss d
  | []::xs,i,d => scan env ev v hit miss xs (i+1) (d.or (some i))
  | (x::ys)::xs,i,d =>
    alternatives env ev v (hit i) (scan env ev v hit miss xs (i+1) d) (x::ys)

-- Lower the ordered rows to one flat sequence of conditional branches
-- and a single final jump. There are no empty tests in target code.
structure Table (F : Type) where
  code : List (Pattern F × Nat)
  defaultAt : Option Nat
  count : Nat

def pattern (g : E → F) (p : Pattern E) : Pattern F := ⟨p.op,g p.rhs⟩

def flatten (g : E → F) : Rows E → Nat → List (Pattern F × Nat)
  | [],_ => []
  | row::xs,i => row.map (fun p => (pattern g p,i)) ++ flatten g xs (i+1)

def otherwise : Rows E → Nat → Option Nat
  | [],_ => none
  | row::xs,i => if row.isEmpty then some i else otherwise xs (i+1)

def table (g : E → F) (rows : Rows E) : Table F :=
  ⟨flatten g rows 0,otherwise rows 0,rows.length⟩

def execute (env : Env) (ev : Eval F) (v : Value) (hit : Nat → Run) (last : Run) :
    List (Pattern F × Nat) → Run
  | [] => last
  | (x,k)::xs => test true env ev v x (hit k) (execute env ev v hit last xs)

variable {ev : Eval E} {run : Eval F} {g : E → F}

theorem testSame (same : ∀ e, run (g e) = ev e) (env v p yes no) :
    test true env run v (pattern g p) yes no = test false env ev v p yes no := by
  have h : ∀ op args w, (ThorExpressionOps.engine World true env.cfg.word env.lib).run op args w =
      (ThorExpressionOps.engine World false env.cfg.word env.lib).run op args w :=
    (ThorExpressionOps.linked World env.cfg.word env.lib).agrees
  funext w
  simp only [test,pattern,same,bindSame,h]

theorem oneRow (same : ∀ e, run (g e) = ev e) (env v hit last i tail xs) :
    execute env run v hit last (xs.map (fun p => (pattern g p,i)) ++ tail) =
      alternatives env ev v (hit i) (execute env run v hit last tail) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.cons_append,execute,alternatives,ih,testSame same]

theorem search (same : ∀ e, run (g e) = ev e) (env v hit miss rows i) (d : Option Nat) :
    execute env run v hit (fallback hit miss (d.or (otherwise rows i))) (flatten g rows i) =
      scan env ev v hit miss rows i d := by
  induction rows generalizing i d with
  | nil => cases d <;> rfl
  | cons row xs ih =>
    cases row with
    | nil =>
      simp only [flatten,List.map_nil,List.nil_append,scan]
      cases d <;> exact ih _ (some _)
    | cons x ys =>
      rw [flatten,oneRow same]
      simp only [otherwise,List.isEmpty_cons,Bool.false_eq_true,ite_false,ih,scan]

def choose (env : Env) (ev : Eval E) (p : Site) (subject : E)
    (rows : Rows E) (hit : Nat → Run) (miss : Run) : Run := fun w =>
  bindOut false env (ev subject w) fun xs u =>
    match xs with
    | [v] => scan env ev v hit miss rows 0 none u
    | _ => fail p .malformed u

def lookup (env : Env) (run : Eval F) (p : Site) (subject : F)
    (t : Table F) (hit : Nat → Run) (miss : Run) : Run := fun w =>
  bindOut true env (run subject w) fun xs u =>
    match xs with
    | [v] => execute env run v hit (fallback hit miss t.defaultAt) t.code u
    | _ => fail p .malformed u

theorem selection (same : ∀ e, run (g e) = ev e) (env p subject rows hit miss) :
    lookup env run p (g subject) (table g rows) hit miss =
      choose env ev p subject rows hit miss := by
  have eq (v : Value) := search same env v hit miss rows 0 none
  simp only [Option.or] at eq
  funext w
  simp only [lookup,choose,table,same,bindSame,eq]

-- Switch on the entire RHS. A bare break arm is an ordinary completion
-- of this assignment. No store occurs, even if surrounded by a loop.
structure Choice (E : Type) where
  subject : E
  rows : Rows E
  value : Nat → Option E

def resultArm (b : Bool) (env : Env) (ev : Eval E) (p : Site)
    (ds : List Saved) (x : Option E) : Run :=
  match x with
  | none => pass
  | some rhs => fun w =>
    bindOut b env (ev rhs w) fun xs u =>
      let writes := if b then ThorAssignments.targetStores else ThorAssignments.sourceStores
      bindOut b env (writes p env.cfg.word ds xs u) (fun _ => pass)

def assign (env : Env) (ev : Eval E) (p : Site) (dst : List (Destination E)) (x : Choice E) :
    Run := fun w =>
  match ThorAssignments.collect ev dst w with
  | .ok u ds =>
    choose env ev p x.subject x.rows (fun i => resultArm false env ev p ds (x.value i))
      (fail p .panic) u
  | .leave n u => escape false env n u
  | .diverge u => ⟨.diverged,u⟩

structure Branches (F : Type) where
  subject : F
  code : Table F
  arm : Nat → Option F

def lower (g : E → F) (x : Choice E) : Branches F :=
  ⟨g x.subject,table g x.rows,fun i => (x.value i).map g⟩

def saveAssign (env : Env) (run : Eval F) (p : Site) (dst : List (Destination F))
    (x : Branches F) : Run := fun w =>
  match ThorAssignments.save run dst w [] with
  | .ok u ds =>
    lookup env run p x.subject x.code (fun i => resultArm true env run p ds (x.arm i))
      (fail p .panic) u
  | .leave n u => escape true env n u
  | .diverge u => ⟨.diverged,u⟩

theorem arms (same : ∀ e, run (g e) = ev e) (env p ds x) :
    resultArm true env run p ds (x.map g) = resultArm false env ev p ds x := by
  cases x with
  | none => rfl
  | some rhs =>
    have eq : ThorAssignments.targetStores = ThorAssignments.sourceStores :=
      funext fun p => funext fun word => funext fun ds => funext fun vs =>
        funext fun w => ThorAssignments.storesSame p word ds vs w
    simp only [resultArm,Option.map_some,ite_true,Bool.false_eq_true,ite_false,
      eq,same,bindSame]

theorem switchWrite (same : ∀ e, run (g e) = ev e) (env p ds x) :
    saveAssign env run p (ds.map (mapDest g)) (lower g x) = assign env ev p ds x := by
  funext w
  simp only [saveAssign,assign,lower,ThorAssignments.order same,arms same,selection same,escapeSame]

theorem skip (env p ds w) : resultArm true env run p ds none w = pass w := rfl

end ThorRegionSwitch
