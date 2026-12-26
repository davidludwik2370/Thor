import ThorLocalNative

/- Allocator captures are indexed by *argument site*, not by the result
   position. Multiple mixed result slots can name the same argument. -/
namespace ThorRenderBindings
abbrev Map := Nat → Option (List String)
abbrev Capture := Nat × String
abbrev Undo := Nat × Option (List String)

def update (m : Map) (i : Nat) (v : Option (List String)) : Map :=
  fun j => if j == i then v else m j

def push (m : Map) (arg : Nat) (owner : String) :=
  update m arg (some ((m arg).getD [] ++ [owner]))

-- The undo list is in restoration order (reverse iteration in Rust).
def install : List Capture → Map → Map × List Undo
  | [],m => (m,[])
  | (i,x)::xs,m =>
    let (n,undo) := install xs (push m i x)
    (n,undo ++ [(i,m i)])

def restore : List Undo → Map → Map
  | [],m => m
  | (i,v)::xs,m => restore xs (update m i v)

theorem undoAppend (xs ys m) :
    restore (xs ++ ys) m = restore ys (restore xs m) := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih => cases x; simp [restore,ih]

theorem restored (xs m) : restore (install xs m).2 (install xs m).1 = m := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | mk i s =>
      simp only [install,undoAppend,ih,restore]
      funext j
      by_cases same : j = i <;> simp [update,push,same]

def owners (xs : List Capture) (i : Nat) :=
  xs.filterMap fun (j,x) => if j == i then some x else none

theorem ordered (xs m i) :
    ((install xs m).1 i).getD [] = (m i).getD [] ++ owners xs i := by
  induction xs generalizing m with
  | nil => simp [install,owners]
  | cons x xs ih =>
    rcases x with ⟨j,v⟩
    by_cases same : i = j
    · subst i; simp [install,ih,owners,push,update]
    · simp [install,ih,owners,push,update,same,Ne.symm same]

-- No mutation during discovery. Nothing escapes the frame on an error
-- before or during rendering. An inner frame starts with the outer map.
def frame {A E : Type} (plan : Except E (List Capture))
    (render : Map → Except E A) (m : Map) : Except E A × Map :=
  match plan with
  | .error e => (.error e,m)
  | .ok xs =>
    let (n,undo) := install xs m
    (render n,restore undo n)

theorem atomic {A E : Type} (plan : Except E (List Capture))
    (render : Map → Except E A) (m) :
    frame plan render m = (plan.map (fun xs => (install xs m).1) >>= render,m) := by
  cases plan with
  | error => rfl
  | ok xs => simp only [frame,restored]; rfl

-- The planner keeps unmarked results and blank slots when computing the
-- origin of a marked binding. No top-level expression count approximation.
def captureAt (widths : List Nat) (arg : Nat × Nat → Option Nat) (slot : Nat)
    (stem : String) (name : Nat) : Option Capture := do
  let result ← (ThorLocalPlan.positions widths)[slot]?
  return (← arg result, ThorLocalPlan.variableName stem name)

theorem producer (pre : List Nat) (w : Nat) (post : List Nat) {j} (lt : j < w)
    {arg : Nat × Nat → Option Nat} {i} (hit : arg (pre.length,j) = some i) (stem name) :
    captureAt (pre ++ w::post) arg (pre.sum + j) stem name =
      some (i,stem ++ "scope_allocator_" ++ toString name) := by
  simp [captureAt,ThorLocalPlan.atResult pre w post lt 0,hit,ThorLocalPlan.names]

end ThorRenderBindings
