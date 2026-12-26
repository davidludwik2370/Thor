import P3GeneralSourceArgumentStage

/- Resume a blocked application in the lexical environment obtained
   from the ordinary statement reader. The cursor identifies which
   operands precede it. Only the existing scheduler executes jobs. -/
namespace Production.Standard.General.Source.Raw.Compile.Arguments
open ThorFrontParse (Tree)
open PartC (Callee Site Value)
open Sequence.Fold
set_option autoImplicit false

abbrev Prior := List (Operand × Frame)

structure Await where
  call : Tree
  frame : Frame
  inputs : Operand.Actuals
  receiver : Operand.Receiver
  prior : Prior

-- A completed child must contribute its own earlier demands, including
-- the lazy guards inside it. Only a blocked child may contain the hole.
structure Cursor where
  value : Option Operand
  seek : Frame → Option Await

def first (xs : List (Cursor × Frame)) : Option Await := do
  let mut prior := []
  for (x,f) in xs do
    if let some v := x.value then
      prior := (v,f) :: prior
    else if let some w := x.seek f then
      return {w with prior := prior.reverse ++ w.prior}
  none

def below (xs : Parts Cursor) (nodes : List Tree) (f : Frame) : Option Await := do
  first (← nodes.mapM fun t => do return (← part xs t.span,f))

-- Reuse the expression reader for every completed operand. Do not
-- enter a type, an inactive compile-time arm or a nested declaration.
def seekAt (c : Body.Context) (bs : Lexical) (t : Tree) (xs : Parts Cursor)
    (f : Frame) : Option Await := do
  let h := header t
  let atRole := fun role => do part xs (← child t role).span
  match h.kind with
  | "Call" =>
    if let some force := Operand.marker t then
      return ← below xs (← group t "args")
        {f with suppress := f.suppress || force || mode c.cmd != .override}
    let callee ← child t "callee"
    if let some .query := Body.readType c bs callee then none else
      if let some w := below xs (← group t "args") f then return w
      guard ((c.src.stagedArgs.lookup (c.head.key,site c.unit t)).isNone)
      let (r,args) ← operands c bs t (xs.map fun (node,x) => (node,x.value))
      guard (!(← waiting c.unit t args r).isEmpty)
      return ⟨t,f,args,r,[]⟩
  | "WhenExpr" =>
    let flag ← ((← (← atRole "cond").value).scalar.bind Constant.flag?)
    (← atRole (if flag then "x" else "y")).seek f
  | "FieldValue" => (← atRole "value").seek f
  | "Binary" =>
    let left ← atRole "left"
    let right ← atRole "right"
    let some x := left.value | return ← left.seek f
    let g := if h.op == "&&" || h.op == "||" then f.arm x (h.op == "&&") else f
    first [(left,f),(right,g)]
  | "Ternary" =>
    let test ← atRole "cond"
    let some x := test.value | return ← test.seek f
    first [(test,f),(← atRole "x",f.arm x true),(← atRole "y",f.arm x false)]
  | "Paren" | "Unary" | "Deref" | "Selector" => (← atRole "expr").seek f
  | "Index" | "Slice" => first (xs.map fun (_,x) => (x,f))
  | "Compound" => below xs (← group t "elems") f
  | _ => none

def cursor (c : Body.Context) (bs : Lexical) :=
  fold fun t xs => Cursor.mk (Body.expression c bs t) (seekAt c bs t xs)

def locate (c : Body.Context) (focus : Body.Focus) : Option Await := do
  let f : Frame := {owner := c.head.key, path := focus.guards}
  let w ← first (focus.roots.map fun t => (cursor c focus.env t,f))
  let prior := focus.prior.filterMap fun u =>
    if u.typeOnly then none else some (u.operand,{f with path := u.guards})
  return {w with prior := prior ++ w.prior}

-- Fixed typed images round-trip through ScalarInput. The same owner
-- may use the same site in another instance with a different value.
def record {s cmd} (rs : Body.Rows s cmd) (owner : Callee) (sites : List Site)
    (saved : Saved) (arg : Site × Operand.Actual) : Option (Option Value) := do
  let x ← arg.2.term
  let (_,result) ← supply rs owner sites saved arg
  if !closed rs false x || hasRuntimeCall sites x then return none
  let some (.exact v) := result.term | none
  return some (← ScalarInput.bind (← x.known) v)

theorem otherInstance {s cmd} {rs : Body.Rows s cmd} {owner other : Callee}
    (diff : other ≠ owner) (p vs sites saved arg) :
    record rs owner sites (((other,p),vs)::saved) arg = record rs owner sites saved arg := by
  simp only [record,separate diff]

theorem localOnly {s cmd} {rs : Body.Rows s cmd} {owner sites saved arg image}
    (hit : record rs owner sites saved arg = some (some image)) :
    image.references = [] ∧ ∃ x, ScalarInput.read image = some x := by
  simp only [record,Bind.bind,Option.bind_eq_some_iff] at hit
  obtain ⟨x,_,⟨p,result⟩,_,hit⟩ := hit
  split at hit
  · simp at hit
  split at hit
  · simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
    obtain ⟨_,_,_,h,rfl⟩ := hit
    obtain ⟨_,empty,y,_,eq⟩ := ScalarInput.exactValue h
    exact ⟨empty,y,eq⟩
  · contradiction

def insert (s : Universe) (k : Callee × Site) (images : ArgumentImages) : Option Universe := do
  guard ((s.stagedArgs.lookup k).isNone)
  return {s with stagedArgs := (k,images)::s.stagedArgs}

theorem conserved {s k images u} (ok : insert s k images = some u) :
    u.files = s.files ∧ u.project = s.project ∧ u.computed = s.computed ∧
    s.stagedArgs.lookup k = none ∧ u.stagedArgs.lookup k = some images ∧
    ∀ p, p ≠ k → u.stagedArgs.lookup p = s.stagedArgs.lookup p := by
  simp only [insert,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,h,rfl⟩ := ok
  have fresh : s.stagedArgs.lookup k = none := by simpa [guard] using h
  refine ⟨rfl,rfl,rfl,fresh,by simp [List.lookup],?_⟩
  intro p ne
  have different : (p == k) = false := by simpa using ne
  simp [List.lookup,different]

def advance (c : Body.Context) (w : Await) (previous : Saved)
    (next : Universe → Saved → Script) : Script :=
  match prepare c w.call w.receiver w.inputs w.frame.path w.frame.suppress w.prior with
  | none => .gap
  | some (ids,rs,sites,tasks) =>
    resume rs (fun saved =>
      let available := sites.filter fun p => (saved.lookup (c.head.key,p)).isSome
      let images := ids.mapM fun i => do
        let arg ← w.inputs[i]?
        return (i,← record rs c.head.key available saved arg)
      match images.bind (insert c.src (c.head.key,site c.unit w.call)) with
      | some src => next src saved
      | none => .gap) tasks previous

-- Demand specializations through the same edges as the ordinary
-- checker. An unused generic body cannot request a host process.
abbrev Blocked := Body.Context × Await

def blocked (c : Body.Context) (d : Decl) (spec : Option Specialization) :
    Option Blocked := do
  let .error (.inr focus) ← (Body.elaborate c d spec).run | none
  return (c,← locate c focus)

def instanceAt (s : Universe) (a : Catalog.Answers) (cmd : Argv.Command)
    (edge : Direct) : Option Blocked := do
  let x ← edge.selection
  guard (x.substitution == some edge.head.key.2)
  let d ← declared s a edge.head.key.1
  let (sig,_) ← d.routine
  guard (Body.applicable s a sig edge.head x)
  blocked ⟨s,a,cmd,d.unit,edge.head⟩ d (some x)

def instances {s cmd} (a : Catalog.Answers) (seed : List Direct) :
    Nat → Body.Instances s cmd → Option Blocked
  | 0,_ => none
  | n+1,xs =>
    match Body.step a seed xs with
    | none => (Body.frontier seed xs).findSome? (instanceAt s a cmd)
    | some none => none
    | some (some next) => instances a seed n next

def find (s : Universe) (cmd : Argv.Command) : Option Blocked := do
  let a := Question.answers (← Question.solve s)
  let keys ← Check.active s a
  let available := keys.filterMap (Check.member s a cmd)
  let here := keys.findSome? fun k => do
    guard (!available.any (·.key == k))
    let d ← declared s a k
    let h ← Types.signature s a k
    blocked ⟨s,a,cmd,d.unit,h⟩ d none
  let children := here.toList.flatMap fun (_,w) =>
    w.prior.flatMap (fun x => x.1.targets) ++
      w.inputs.flatMap (fun x => x.2.term.toList.flatMap Operand.targets)
  let seed := Check.seeds a available ++ children
  instances (s := s) (cmd := cmd) a seed (keys.length+1) [] <|> here

end Production.Standard.General.Source.Raw.Compile.Arguments
