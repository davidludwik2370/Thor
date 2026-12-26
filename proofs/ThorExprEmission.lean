import ThorExprNative

/- Renderer for checked single-file expressions. It derives all offsets from
   source tokens. Nested helpers see the parent frame, never the source env.
   A failed lookup or unconsumed position rejects reconstruction. -/
namespace ThorExprEmission
open ThorInput ThorExprCapture
namespace P
open ThorExprPlan

def helperName (pre : Bytes) (addr : Bool) (a b : Nat) : Bytes :=
  read (fun
    | .pre => pre
    | .flavor => if addr then word "address" else word "access"
    | .start => decimal a
    | .finish => decimal b
    | .variant => word (suffix false false)
    | _ => []) name

def formal (pre : Bytes) (n : Nat) :=
  read (fun | .pre => pre | .index => decimal n | _ => []) param

def decl (pre : Bytes) (n : Nat) :=
  read (fun | .pre => pre | .index => decimal n | .formal => formal pre n | _ => []) declaration

def spelling (pre : Bytes) (n : Nat) (ref : Bool) :=
  read (fun | .formal => formal pre n | .deref => if ref then [94] else [] | _ => []) alias

theorem refValue (pre : Bytes) (n : Nat) (ref : Bool) :
    spelling pre n ref = [40] ++ formal pre n ++ (if ref then [94] else []) ++ [41] := by
  cases ref <;> simp [spelling,ThorExprPlan.read,alias,List.append_assoc]

end P

structure Binding where
  source : Bytes
  value : Bytes
  argument : Bytes
  byRef : Bool
  deriving Repr

abbrev Names := Nat → Option Binding

def initial (env : Env) : Names := fun i => do
  let x ← env.find? (fun x => x.id == i)
  guard ((resolve x.name env).any (·.id == i))
  let arg := if x.localBinding then [38,40] ++ x.name ++ [41] else x.name
  return ⟨x.name,x.name,arg,x.localBinding⟩

def forward (pre : Bytes) (i : Nat) (x : Binding) : Binding :=
  let value := P.spelling pre i x.byRef
  ⟨x.source,value,if x.byRef then P.formal pre i else value,x.byRef⟩

def inner (pre : Bytes) (xs : List Binding) : Names := fun i =>
  xs[i]?.map (forward pre i)

theorem passing (pre : Bytes) (i : Nat) (x : Binding) :
    (forward pre i x).argument =
      if x.byRef then P.formal pre i else (forward pre i x).value := rfl

structure Context where
  src : Bytes
  path : Bytes
  pre : Bytes
  owner : Bytes

structure Rendered where
  text : Bytes
  stop : Nat
  rest : Tokens
  defs : List Bytes := []
  deriving Repr

def piece (src : Bytes) (a b : Nat) := (src.drop a).take (b-a)

def access (c : Context) (addr : Option Nat) (args : List Binding)
    (start key stop : Nat) (base value : Bytes) (child : Rendered) (rest : Tokens) : Rendered :=
  let pre := c.pre
  let ht := P.helperName pre addr.isSome start stop
  let stem := pre ++ word "access_" ++ decimal start
  let b := stem ++ word "_base"
  let i := stem ++ word "_bound_0"
  let seq := pre ++ word "sequence"
  let r := pre ++ word "Result"
  let formals := (List.range args.length).flatMap fun k => P.decl pre k ++ [44,32]
  let head := ht ++ word " :: proc \"odin\"(" ++ formals ++ [36] ++
    r ++ word ": typeid) -> " ++ r ++ word " {\n"
  let dead := match addr with
    | some n => word "when false { return " ++ pre ++ word "expression_error_" ++
                decimal start ++ [95] ++ decimal n ++ word "_end} else {"
    | none => []
  let info := sourceInfo c.src c.path c.owner key
  let bodyText := dead ++ b ++ word " := " ++ value ++ [10] ++ i ++ word " := " ++
      child.text ++ word "\nreturn " ++ (if addr.isSome then [38] else []) ++ [40] ++ b ++
      word ")[" ++ seq ++ word ".normalize(len(" ++ b ++ word ")," ++ i ++ [44] ++ info ++
      word ",checked=true)]" ++ (if addr.isSome then [125] else []) ++ word "\n}\n"
  let actuals := args.flatMap (fun x => x.argument ++ [44,32])
  let call := ht ++ [40] ++ actuals ++ (if addr.isSome then [94] else []) ++
    word "type_of(" ++ seq ++ word ".element(" ++ base ++ [41,41,41]
  ⟨if addr.isSome then [40] ++ call ++ [41,94] else call, stop, rest, (head ++ bodyText)::child.defs⟩

def render (c : Context) : Nat → Names → IR → Tokens → Option Nat → Option Rendered
  | 0, _, _, _, _ | _, _, _, [], _ => none
  | n+1, names, ir, t::ts, addr => do
    let gap := piece c.src
    let endT := t.pos+t.text.length
    if t.text == [40] then
      let a::_ := ts | none
      let r ← render c n names ir ts addr
      let b::rest := r.rest | none
      guard (b.text == [41])
      return ⟨gap t.pos a.pos ++ r.text ++ gap r.stop (b.pos+1),b.pos+1,rest,r.defs⟩
    match ir with
    | .literal ds =>
      guard (ds == t.text)
      return ⟨ds, endT, ts, []⟩
    | .slot i =>
      let x ← names i
      guard (x.source == t.text)
      return ⟨x.value, endT, ts, []⟩
    | .neg e =>
      let a::_ := ts | none
      guard (t.text == [45])
      let r ← render c n names e ts none
      return {r with text := gap t.pos a.pos ++ r.text}
    | .call f e =>
      let l::a::tail := ts | none
      guard (t.text == f && l.text == [40])
      let r ← render c n names e (a::tail) none
      let b::rest := r.rest | none
      guard (b.text == [41])
      return ⟨gap t.pos a.pos ++ r.text ++ gap r.stop (b.pos+1),b.pos+1,rest,r.defs⟩
    | .replace f i j =>
      let a::b::x::comma::y::d::rest := ts | none
      let u ← names i
      let v ← names j
      guard (t.text == f && a.text == [40] && b.text == [38] && x.text == u.source &&
        comma.text == [44] && y.text == v.source && d.text == [41])
      return ⟨gap t.pos x.pos ++ u.value ++ gap (x.pos+x.text.length) y.pos ++ v.value ++
        gap (y.pos+y.text.length) (d.pos+1),d.pos+1,rest,[]⟩
    | .helper actuals i index =>
      let l::a::tail := ts | none
      let args ← actuals.mapM names
      let x ← args[i]?
      guard (l.text == [91] && x.source == t.text)
      let bindings := inner c.pre args
      let u ← bindings i
      let child ← render c n bindings index (a::tail) none
      let d::rest := child.rest | none
      guard (d.text == [93])
      if let .literal _ := index then
        return ⟨x.value ++ gap endT (d.pos+1),d.pos+1,rest,[]⟩
      return access c addr args t.pos a.pos (d.pos+1) x.value u.value child rest

-- A helper belongs to the innermost block at the use site. A return in
-- an early-exit block has a different owner from its guard.
def enter (stack : List Nat) (t : Token) :=
  if t.text == [123] then (t.pos+1)::stack
  else if t.text == [125] then stack.tail else stack

def opening (ts : Tokens) (pos : Nat) :=
  ((ts.takeWhile (·.pos < pos)).foldl enter []).head?

theorem nested (stack : List Nat) (left right : Nat) :
    enter (enter stack ⟨[123],left⟩) ⟨[125],right⟩ = stack := by
  simp [enter]

abbrev Blocks := List (Nat × List Bytes)

def includeDefs (pos : Nat) (ds : List Bytes) : Blocks → Blocks
  | [] => [(pos,ds)]
  | (i,old)::rest =>
    if pos == i then (pos,ds ++ old)::rest
    else if pos < i then (pos,ds)::(i,old)::rest
    else (i,old)::includeDefs pos ds rest

def blockEdit (b : Nat × List Bytes) :=
  let bodyText := (orderedText (b.2.map fun d => (d,d))).flatMap fun d => 10::d.2
  Edit.mk b.1 b.1 bodyText

structure State where
  counter : Nat := 0
  edits : List Edit := []
  defs : Blocks := []

def row (c : Context) (ts : Tokens) (names : Names) :
    List (Term × Bool) → List Nat → State → Option State
  | [], [], state => some state
  | [], _::_, _ | _::_, [], _ => none
  | (e,addr)::es, pos::ps, s => do
    let start := ts.dropWhile (·.pos < pos)
    guard (start.head?.any (·.pos == pos))
    let r ← render c (start.length+1) names (ThorExprNative.compile id e) start
      (if addr then some s.counter else none)
    let owner ← opening ts pos
    let next := if r.defs.isEmpty then s else
      { counter := if addr then s.counter+1 else s.counter
        edits := ⟨pos,r.stop,r.text⟩ :: s.edits
        defs := includeDefs owner r.defs s.defs }
    row c ts names es (ps.drop (leaves e-1)) next

def step (c : Context) (ts : Tokens) (s : State) (e : Event) : Option State := do
  let run := row c ts (initial e.locals)
  let vals := fun (xs : List Term) => xs.map fun t => (t,false)
  match e.op with
  | .assign l r => run ((l.map fun t => (t,true)) ++ vals r) e.positions s
  | .init .. | .result .. => run (vals (operands e.op)) e.positions.tail s
  | .early .. => run (vals (operands e.op)) e.positions s
  | .sectionOf _ _ _ lo hi =>
    guard (lo.all immediate && hi.all immediate)
    return s
  | _ => return s

def procedure (src path pre : Bytes) (ts : Tokens) (s : State) (p : Procedure) :
    Option State := do
  let t ← p.events.foldlM (step ⟨src,path,pre,p.name⟩ ts) { counter := s.counter }
  if t.defs.isEmpty then return s
  let inserts := t.defs.map blockEdit
  let allEdits := combine (inserts.length+t.edits.length) inserts t.edits.reverse
  return {counter := t.counter, edits := allEdits.reverse ++ s.edits}

def image (src path salt : Bytes) (ps : List Procedure) : Option Bytes := do
  guard (salt.length == 12 && salt.all (fun c => digit c || (97 ≤ c && c ≤ 102)))
  guard (!path.isEmpty && path.all (fun c => 32 ≤ c && c ≤ 126 && c != 34 && c != 92))
  let ts ← scan src 0 [] []
  let pre := word "__thor_" ++ salt ++ [95]
  let s ← ps.foldlM (procedure src path pre ts) {}
  let patches := s.edits.reverse
  let simple := combine ts.length (promotions ps) (eraseMarkers ts)
  let out ← applyEdits src 0 (combine (simple.length+patches.length) patches simple)
  let imports := if ps.any needsMeta then
    word "\nimport " ++ pre ++ word "meta \"base:intrinsics\"\n" else []
  return out ++ defaultText pre ps ++ imports ++ if patches.isEmpty then [] else
    word "\nimport " ++ pre ++ word "sequence \"__thor_runtime:sequence\"\n"


-- A partition of the input. The untouched segments occur literally in
-- the output, including line breaks, comments and whitespace.
inductive Partition : Nat → Bytes → List Edit → Bytes → Prop
  | done (n : Nat) (src : Bytes) : Partition n src [] src
  | splice (n : Nat) (x : Edit) (kept removed tail : Bytes) (xs : List Edit) (out : Bytes)
      (start : x.start = n + kept.length) (finish : x.stop = x.start + removed.length)
      (rest : Partition x.stop tail xs out) :
      Partition n (kept ++ removed ++ tail) (x::xs) (kept ++ x.replacement ++ out)

theorem partition {src n edits out} (h : applyEdits src n edits = some out) :
    Partition n src edits out := by
  induction edits generalizing n src out with
  | nil => simp only [applyEdits,Option.some.injEq] at h; subst out; exact .done _ _
  | cons x xs ih =>
    rw [applyEdits] at h
    have good : (n ≤ x.start && x.start ≤ x.stop && x.stop ≤ src.length+n) = true := by
      apply Classical.byContradiction; intro bad
      rw [guard, ite_eq_right bad] at h; contradiction
    rw [good] at h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at good
    simp only [guard, pure, bind, Option.bind_eq_some_iff, Option.some.injEq, ite_true] at h
    obtain ⟨_,_,ys,rest,rfl⟩ := h
    have range : x.start - n ≤ src.length := by omega
    have h1 : (src.take (x.start-n)).length = x.start-n := by
      rw [List.length_take,Nat.min_eq_left range]
    have h2 : ((src.drop (x.start-n)).take (x.stop-x.start)).length = x.stop-x.start := by
      rw [List.length_take,List.length_drop,Nat.min_eq_left (by omega)]
    have more := ih rest
    have q := Partition.splice n x (src.take (x.start-n))
      ((src.drop (x.start-n)).take (x.stop-x.start)) _ _ _ (by omega) (by omega) more
    rw [List.append_assoc, show x.stop-n = x.start-n+(x.stop-x.start) by omega,
      ← List.drop_drop,List.take_append_drop,List.take_append_drop] at q
    exact q

theorem complete {src n edits out} (h : Partition n src edits out) :
    applyEdits src n edits = some out := by
  induction h with
  | done => rfl
  | splice n x kept removed tail xs out a b _ ih =>
    have ok : (n ≤ x.start && x.start ≤ x.stop &&
        x.stop ≤ (kept ++ removed ++ tail).length+n) = true := by
      simp only [List.length_append,Bool.and_eq_true,decide_eq_true_eq]; omega
    have first : x.start-n = kept.length := by omega
    have last : x.stop-n = (kept ++ removed).length := by rw [List.length_append]; omega
    rw [applyEdits,ok,first,last,List.drop_left,ih,List.append_assoc kept removed,List.take_left]
    rfl

end ThorExprEmission
