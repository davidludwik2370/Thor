import P3RichExpr

/- Integer slice services under the default successful allocator. Only
   the public result escapes. No callback receives an intermediate array.
   In particular a callback may change later input elements through an
   alias. A host List.map on bytes captured at entry would be incorrect. -/
namespace Production.Standard.Calls.Series
open PartC
open Flow (Instruction)
set_option autoImplicit false

abbrev Word := BitVec 64

def insert (x : Word) : List Word → List Word
  | [] => [x]
  | a :: rest => if x.toInt ≤ a.toInt then x :: a :: rest else a :: insert x rest

-- Prefer a structurally recursive specification for reduction by the
-- kernel. There is no stability or implementation-cost requirement.
def sortedCopy (xs : List Word) := xs.foldr insert []

def image (xs : List Word) : Value :=
  ⟨"[]int",xs.flatMap (fun x => (Pilot.encode x).bits),[]⟩

def display (xs : List Word) : Datum :=
  let body := String.intercalate ", " (xs.map (fun x => toString x.toInt))
  textChunk (ThorFrontResolve.spelling ("[" ++ body ++ "]"))

variable {α : Type} (p : Site) (resume : List Step → List Datum → α)

def enter (op : Op) (stack : List Datum) : Option (Instruction α) := do
  if op == .pmap then
    let .number workers::.pointer target::.view input::rest := stack | none
    guard (input.size % 8 == 0)
    -- Even an empty batch must validate a negative request. An allocation
    -- or a callback invocation is never necessary to trigger this error.
    if workers.toInt < 0 then return .stop (.trapped p "pmap: workers must be nonnegative")
    return .allocate p p.2.1 p.2.1 ⟨"[]int",List.replicate input.size 0,[]⟩ fun w =>
      resume [.scan p {op,input,target,output := some w} (.fork workers.toInt)] rest
  let (addr,source) ← if op.callback.isSome then do
      let .pointer addr::vs := stack | none
      pure (addr,vs)
    else pure (none,stack)
  let .view input::vs := source | none
  guard (input.size % 8 == 0)
  let cursor : Cursor := {op, input, target := addr}
  if op == .fmap then
    return .allocate p p.2.1 p.2.1 ⟨"[]int",List.replicate input.size 0,[]⟩ fun w =>
      resume [.scan p {cursor with output := some w} .read] vs
  return .advance none none (resume [.scan p cursor .read] vs)

def finish (c : Cursor) (vs : List Datum) : Option (Instruction α) := do
  match c.op with
  | .sum => return .advance none none (resume [] (.number c.total::vs))
  | .fmap | .pmap => return .advance none none (resume [] (.view (← c.output)::vs))
  | .display => return .advance none none (resume [] (display c.rev.reverse::vs))
  | .sorted | .filter =>
    let vals := if c.op == .sorted then sortedCopy c.rev.reverse else c.rev.reverse
    return .allocate p p.2.1 p.2.1 (image vals) fun w => resume [] (.view w::vs)

def visit (c : Cursor) (vs : List Datum) (x : Word) : α :=
  if let some a := c.op.callback then
    resume [.indirect p a false,.scan p c (.save x)] (.number x::.pointer c.target::vs)
  else
    let next := {c with index := c.index+1}
    let accumulated := if c.op == .sum then {next with total := c.total+x}
                       else {next with rev := x::c.rev}
    resume [.scan p accumulated .read] vs

def scan (c : Cursor) (phase : Phase) (stack : List Datum) : Option (Instruction α) := do
  match phase with
  -- Nested execution is serial. At top level the scheduler intercepts
  -- the fork before resuming the parent with the completed output.
  | .fork _ => return .advance p none (resume [.scan p c .read] stack)
  | .read =>
    if c.index * 8 == c.input.size then finish p resume c stack
    else
      return .load p c.input (c.index * 8) 8 "int" fun v =>
        visit p resume c stack (Pilot.decode v)
  | .save x =>
    let next := {c with index := c.index+1}
    match c.op,stack with
    | .fmap,.number y::vs | .pmap,.number y::vs =>
      return .store p (← c.output) (c.index * 8) (Pilot.encode y)
        (resume [.scan p next .read] vs)
    | .filter,.flag keep::vs =>
      let kept := if keep then {next with rev := x::c.rev} else next
      return .advance none none (resume [.scan p kept .read] vs)
    | _,_ => none

end Production.Standard.Calls.Series
