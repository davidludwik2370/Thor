import P3GeneralSourceDemand

namespace Production.Standard.General.Source.Raw.Compile
open PartC (Site Callee)
open Resolved.Core
set_option autoImplicit false

-- A guard can use an already known scalar choice. A missing call in
-- the other arm needs no receipt. An unknown active path is a gap.
def selectedValue (ty : Ground) (values tests : List (Ground → Option Item)) : Option Item := do
  guard (values.length == tests.length)
  let mut selected := none
  for (value,test) in values.zip tests do
    let .data (.flag yes) ← test ScalarOp.boolean | none
    if yes then
      guard selected.isNone
      selected := some (← value ty)
  selected

def readWith (native : Site → Option Bool) (saved : LocalResults) : Operand → Ground → Option Item
  | .dispatch ..,_ | .input ..,_ | .unwrap ..,_ => none
  | .exact x,t => x.asType t
  | .directive _ _ x,t => readWith native saved x t
  | .call c _,t => do
    guard (c.output = [(t,.value)])
    let [x] ← saved.lookup c.atCall | none
    return x
  | .choice s args paths,t => do
    guard (s.preferred.length == 1 && s.rows.all fun r => r.2.count == 1)
    let offset := s.selector.toList.length + s.tests.length
    selectedValue t ((args.map (readWith native saved)).drop offset) ((paths.map (readWith native saved)).drop offset)
  | .series op _ args,t => do
    match op.form,t with
    | .length n _,.native "int" => some (.data (.number (BitVec.ofNat 64 n)))
    | .literal b _,.fixed n elem =>
      if args.isEmpty && !b then Fixed.zero (← Slot.ofType t).abi
      else do
        guard (args.length == n)
        return .array (← (args.map (readWith native saved)).mapM (· elem))
    | .construct ty shape fields,_ =>
      guard (ty == t && args.length == fields.length)
      let data ← ((args.map (readWith native saved)).zip fields).mapM fun (read,(elem,_)) => do
        payload (← read elem)
      return .data (← Records.build shape (fields.map Prod.snd) data)
    | .project base elem f,_ =>
      guard (elem == t)
      let [read] := args.map (readWith native saved) | none
      let .data (.record raw) ← read base | none
      return .data (← Records.project raw f)
    | .member n elem neg,.native "bool" =>
      let [key,container] := args.map (readWith native saved) | none
      let x ← key elem
      let .array xs ← container (.fixed n elem) | none
      Slot.contains op.pos x neg xs
    | .element n elem idx _ _,_ =>
      guard (elem == t)
      let [container,key] := args.map (readWith native saved) | none
      let .array xs ← container (.fixed n elem) | none
      let (_,i) ← Scalars.integralValue (← key idx)
      let inherited ← if 0 ≤ i then some true else native op.pos
      xs[← Slot.offset n inherited i]?
    | _,_ => none
  | .compute op _ args,t => do
    guard (op.output = t)
    scalar op (args.map (readWith native saved))

def read := readWith (fun _ => none)

-- Unknown runtime truth suppresses speculative work. An explicit
-- request in that region remains mandatory. An unavailable static
-- guard is a gap, never permission to assume a branch.
variable {s : Universe} {cmd : Argv.Command}

def bounds (s : Universe) (cmd : Argv.Command) (p : Site) : Option Bool := do
  let mode ← FileRules.atSite (s.files.map Prod.fst) p
  return mode.nativeBounds (cmd.has "--odin-compatible")

def active (rs : Body.Rows s cmd) (saved : LocalResults) (mandatory : Bool) : Guards → Option Bool
  | [] => some true
  | (x,b)::more =>
    match readWith (bounds s cmd) saved x ScalarOp.boolean with
    | some (.data (.flag result)) =>
      if b == result then active rs saved mandatory more else some false
    | none =>
      if closed rs false x then none
      else if mandatory then active rs saved mandatory more else some false
    | _ => none

theorem underRuntime {rs : Body.Rows s cmd} {saved x b}
    (unknown : readWith (bounds s cmd) saved x ScalarOp.boolean = none) (runtime : closed rs false x = false)
    (gs : Guards) :
    active rs saved false ((x,b)::gs) = some false ∧
    active rs saved true ((x,b)::gs) = active rs saved true gs := by
  simp [active,unknown,runtime]

theorem inactive {rs : Body.Rows s cmd} {saved x b}
    (known : readWith (bounds s cmd) saved x ScalarOp.boolean = some (.data (.flag (!b)))) (must : Bool) (gs : Guards) :
    active rs saved must ((x,b)::gs) = some false := by
  cases b <;> simp [active,known]

-- Exclude runtime-only calls before ordering jobs. In particular the
-- recursive edge in f(n-1) consumes no compile-time dependency when n
-- is an input. A real cycle of demanded initializers remains open.
def queued (rs : Body.Rows s cmd) : Option (List Request) := do
  let jobs ← written rs
  guard (jobs.map Request.key).Nodup
  return jobs.filter fun j => policy rs j != .retain

-- A folded call can occur inside the body its own helper must run.
-- In a recursive group the pending automatic sites are still ordinary
-- calls in that original body. Requiring their receipts first would
-- deadlock even a terminating recursion. Never do this for an explicit
-- request, a rejection, or a dependency outside the actual call cycle.
def recursivePair (rs : Body.Rows s cmd) (j q : Request) :=
  j.explicitAt.isNone && q.explicitAt.isNone &&
  policy rs j == .execute .value && policy rs q == .execute .value &&
  (j.call.cone rs).contains q.owner &&
  (q.call.cone rs).contains j.owner

def blocks (rs : Body.Rows s cmd) (j q : Request) :=
  (requires rs j).contains q.owner && !recursivePair rs j q

def pick (rs : Body.Rows s cmd) (saved : Saved) (jobs : List Request) : Option Request :=
  jobs.find? fun j =>
    let first := jobs.find? fun q => q.owner == j.owner
    first.any (fun q => q.call.atCall == j.call.atCall) &&
      (active rs (receipts saved j.owner) j.explicitAt.isSome j.path == some false ||
        policy rs j == .reject || !jobs.any (blocks rs j))

def remove (j : Request) (jobs : List Request) :=
  jobs.filter fun q => q.key != j.key

theorem scheduled {rs : Body.Rows s cmd} {j saved jobs} (ok : pick rs saved jobs = some j)
    (on : active rs (receipts saved j.owner) j.explicitAt.isSome j.path = some true)
    {d} (exec : policy rs j = .execute d) :
    j ∈ jobs ∧ ∀ q ∈ jobs, q.owner ∈ requires rs j → recursivePair rs j q := by
  have ready := List.find?_some ok
  refine ⟨List.mem_of_find?_eq_some ok,?_⟩
  simp [on,exec,blocks] at ready
  exact ready.2

theorem prerequisite {rs : Body.Rows s cmd} {j saved jobs} (ok : pick rs saved jobs = some j)
    (on : active rs (receipts saved j.owner) j.explicitAt.isSome j.path = some true)
    {d} (exec : policy rs j = .execute d) {q} (pending : q ∈ jobs)
    (needed : q.owner ∈ requires rs j) :
    j.explicitAt = none ∧ q.explicitAt = none ∧
    policy rs j = .execute .value ∧ policy rs q = .execute .value ∧
    q.owner ∈ j.call.cone rs ∧ j.owner ∈ q.call.cone rs := by
  have pair := (scheduled ok on exec).2 q pending needed
  simp [recursivePair,and_assoc] at pair
  exact pair

theorem consumed {q j : Request} {jobs : List Request} :
    q ∈ remove j jobs ↔ q ∈ jobs ∧ q.key ≠ j.key := by
  simp [remove]

end Production.Standard.General.Source.Raw.Compile
