import ThorLocalAccess

/- Core 8.1e. Positions on target tokens are source origins. First relate the
   local edits to both a byte splice and a declaration in the ordinary Odin
   subgrammar. Then interpret that declaration with an operand stack and
   deferred releases. Child expression lowering has a separate interface. -/
namespace ThorLocalEmission
open ThorFrontGrammar ThorFrontParse ThorLocalSource ThorLocalTyping
open ThorInput (Bytes Token Tokens word flush)
open ThorFrontLex (line)
open ThorFrontInfer (Ty)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def Ordered (ts : Tokens) := ts.Pairwise (fun a b => a.pos < b.pos)
def Acc (ts : Tokens) (p : Nat) :=
  ts.Pairwise (fun a b => b.pos < a.pos) ∧ ∀ t ∈ ts, t.pos < p

theorem Acc.later {ts i j} (a : Acc ts i) (h : i ≤ j) : Acc ts j :=
  ⟨a.1,fun t m => Nat.lt_of_lt_of_le (a.2 t m) h⟩

theorem Acc.push {ts i} (a : Acc ts i) (w) : Acc (⟨w,i⟩::ts) (i+1) := by
  refine ⟨List.pairwise_cons.mpr ⟨a.2,a.1⟩,?_⟩
  intro t m
  rcases List.mem_cons.mp m with rfl|m
  · exact Nat.lt_succ_self _
  · exact Nat.lt_succ_of_lt (a.2 t m)

theorem Acc.endWord {ts i w} (a : Acc ts (i-List.length w)) (b : List.length w ≤ i) :
    Acc (flush i w ts) i := by
  cases w with
  | nil => exact a
  | cons c cs =>
    simp only [flush,List.isEmpty_cons,Bool.false_eq_true,ite_false]
    apply (a.push _).later
    simp only [List.length_cons] at *
    omega

theorem Acc.endLine {ts i} (a : Acc ts i) : Acc (line i ts) (i+1) := by
  cases ts with
  | nil => exact a.later (Nat.le_succ _)
  | cons t ts =>
    rw [line]
    split
    · exact a.push _
    · exact a.later (Nat.le_succ _)

theorem Acc.done {ts i} (a : Acc ts i) : Ordered ts.reverse :=
  List.pairwise_reverse.mpr a.1

theorem scannerOrder {raw p w ts mode out} (h : Lexical raw p w ts mode out)
    (bound : w.length ≤ p) (a : Acc ts (p-w.length)) : Ordered out := by
  induction h with
  | endCode => exact ((a.endWord bound).endLine).done
  | endComment => exact a.endLine.done
  | newlineComment _ ih => exact ih (Nat.zero_le _) a.endLine
  | newline _ ih => exact ih (Nat.zero_le _) (a.endWord bound).endLine
  | symbol _ _ _ _ ih => exact ih (Nat.zero_le _) ((a.endWord bound).push _)
  | joinStart _ ih | commentStart _ ih | hashComment _ ih | blockStart _ ih | whitespace _ _ ih =>
    exact ih (Nat.zero_le _) ((a.endWord bound).later (by simp))
  | joinPad _ _ ih | joinLine _ ih | commentByte _ _ _ ih | nest _ ih | unnest _ ih | closeBlock _ ih | blockByte _ _ _ _ ih =>
    exact ih (Nat.zero_le _) (a.later (by simp <;> omega))
  | single _ _ _ _ ih | triple _ _ _ ih =>
    exact ih (by simp) ((a.endWord bound).later (by simp))
  | close _ _ _ ih | closeTriple _ _ _ ih =>
    exact ih (Nat.zero_le _) ((a.push _).later (by simp <;> omega))
  | interpolation _ _ _ ih =>
    apply ih (Nat.zero_le _)
    simp only [List.length_cons,Nat.add_sub_add_right]
    exact (a.push _).later (by simp <;> omega)
  | escape _ _ ih | quotedByte _ _ _ _ ih | wordByte _ _ _ ih =>
    apply ih (by simp <;> omega)
    simpa using a

theorem groupSub {ts us} (g : Grouped ts us) : (us.map Token.pos).Sublist (ts.map Token.pos) := by
  induction g with
  | nil => exact .slnil
  | last => exact .refl _
  | single _ _ ih => exact .cons_cons _ ih
  | finalPair => exact .cons_cons _ (.cons _ .slnil)
  | pair _ _ _ ih => exact .cons_cons _ (.cons _ ih)
  | triple _ _ _ ih => exact .cons_cons _ (.cons _ (.cons _ ih))

theorem sourceOrder {raw start before ts tail} (h : Source raw start (before ++ (ts ++ tail))) :
    Ordered ts := by
  obtain ⟨scanned,ops,lex,g,l⟩ := h.tokens
  have order := scannerOrder lex (Nat.zero_le _) ⟨.nil,by simp⟩
  have joined : Ordered ops := by
    unfold Ordered at *
    have pos : (scanned.map Token.pos).Pairwise (· < ·) := List.pairwise_map.mpr order
    exact List.pairwise_map.mp (pos.sublist (groupSub g))
  exact (((List.pairwise_append.mp (joined.sublist (retained l))).2.1).sublist
    (List.sublist_append_left _ _))


-- The printer may only erase a name marker or change a one-byte
-- immutable separator. Copy every other token, including nested '>'.
def editsOf : Tree → List Edit
  | .node _ _ _ d => d.edits

def rewrite : Tokens → List Edit → Option Tokens
  | [], es => if es.isEmpty then some [] else none
  | t::ts, [] => some (t::ts)
  | t::ts, (i,j,r)::es =>
    if t.pos < i then (rewrite ts ((i,j,r)::es)).map (t :: ·)
    else if i != t.pos || j != i+1 then none
    else if r == "" && t.text == word "~" then rewrite ts es
    else if r == "=" && t.text == word ">" then (rewrite ts es).map (tok "=" i :: ·)
    else none

inductive Patch : Tokens → List Edit → Tokens → Prop where
  | nil : Patch [] [] []
  | keep (t) : Patch ts es us → Patch (t::ts) es (t::us)
  | drop (i) : Patch ts es us → Patch (tok "~" i::ts) ((i,i+1,"")::es) us
  | set (i) : Patch ts es us → Patch (tok ">" i::ts) ((i,i+1,"=")::es) (tok "=" i::us)

theorem Patch.front {ts i j r es us} (h : Patch ts ((i,j,r)::es) us) :
    ∃ t ∈ ts, t.pos = i := by
  generalize eq : (i,j,r)::es = allEdits at h
  induction h with
  | nil => contradiction
  | keep t _ ih =>
    obtain ⟨x,m,p⟩ := ih eq
    exact ⟨_,List.mem_cons_of_mem _ m,p⟩
  | drop | set => cases eq; exact ⟨_,List.mem_cons_self,rfl⟩

theorem Patch.stream {ts es us} (h : Patch ts es us) (ok : Ordered ts) :
    rewrite ts es = some us := by
  induction h with
  | nil => rfl
  | @keep ts es us t h ih =>
    obtain ⟨lt,rest⟩ := List.pairwise_cons.mp ok
    have eq := ih rest
    cases es with
    | nil =>
      have same : rewrite ts [] = some ts := by cases ts <;> rfl
      rw [same] at eq
      cases eq
      rfl
    | cons e es =>
      obtain ⟨x,m,p⟩ := h.front
      rw [rewrite,ite_eq_left (p ▸ lt x m : t.pos < e.1),eq]
      rfl
  | drop i _ ih | set i _ ih =>
    rw [rewrite]
    simp only [tok,Nat.lt_irrefl,ite_false,bne_self_eq_false,Bool.or_self,
      Bool.false_eq_true,ih (List.pairwise_cons.mp ok).2]
    rfl

theorem Patch.copy (ts : Tokens) {xs es us} (h : Patch xs es us) :
    Patch (ts ++ xs) es (ts ++ us) := by
  induction ts with
  | nil => exact h
  | cons t _ ih => exact .keep t ih

theorem Patch.same (ts) : Patch ts [] ts := by simpa using Patch.copy ts .nil

def physical (e : Edit) : ThorInput.Edit := ⟨e.1,e.2.1,word e.2.2⟩

-- Independent byte relation. Only the indicated original bytes differ.
-- Gaps include the entire preamble, trivia, and the rest of the file.
inductive Spliced : Bytes → Nat → List Edit → Bytes → Prop where
  | same (bs p) : Spliced bs p [] bs
  | erase (gap : Bytes) : Spliced rest (p+gap.length+1) es out →
      Spliced (gap ++ 126::rest) p ((p+gap.length,p+gap.length+1,"")::es) (gap ++ out)
  | write (gap : Bytes) : Spliced rest (p+gap.length+1) es out →
      Spliced (gap ++ 62::rest) p ((p+gap.length,p+gap.length+1,"=")::es) (gap ++ 61::out)

theorem Spliced.bytes {bs p es out} (h : Spliced bs p es out) :
    ThorInput.applyEdits bs p (es.map physical) = some out := by
  induction h with
  | same => rfl
  | erase gap _ ih | write gap _ ih =>
    rw [List.map_cons,ThorInput.applyEdits]
    simp only [physical, List.length_append,List.length_cons]
    simp only [Nat.add_assoc] at ih
    have empty : gap.drop (gap.length+1) = [] := List.drop_eq_nil_of_le (by omega)
    simp [guard,List.drop_append,Nat.add_assoc,empty,ih]
    rw [ite_eq_left (by omega)]
    rfl


theorem splitByte {raw p i c} (le : p ≤ i) (ok : Located raw ⟨[c],i⟩) :
    ∃ gap : Bytes, p+gap.length = i ∧ raw.drop p = gap ++ c::raw.drop (i+1) := by
  obtain ⟨hi,hit⟩ := ok
  change i+1 ≤ raw.length at hi
  change (raw.drop i).take 1 = [c] at hit
  have first := List.take_append_drop 1 (raw.drop i)
  rw [hit,List.drop_drop] at first
  refine ⟨(raw.drop p).take (i-p),by simp; omega,?_⟩
  have rest := List.take_append_drop (i-p) (raw.drop p)
  rw [List.drop_drop,show p+(i-p) = i from by omega,← first] at rest
  exact rest.symm

theorem Patch.splice {ts es us raw p} (h : Patch ts es us) (ord : Ordered ts)
    (loc : ∀ t ∈ ts, t.text ≠ [59] → Located raw t) (base : ∀ t ∈ ts, p ≤ t.pos) :
    ∃ out, Spliced (raw.drop p) p es out := by
  induction h generalizing p with
  | nil => exact ⟨_,.same _ _⟩
  | keep _ _ ih =>
    exact ih (List.pairwise_cons.mp ord).2
      (fun _ m => loc _ (List.mem_cons_of_mem _ m)) (fun _ m => base _ (List.mem_cons_of_mem _ m))
  | drop i _ ih | set i _ ih =>
    obtain ⟨lt,tail⟩ := List.pairwise_cons.mp ord
    obtain ⟨gap,eq,left⟩ := splitByte (i := i) (base _ List.mem_cons_self)
      (loc _ List.mem_cons_self (by intro e; cases e))
    obtain ⟨out,rest⟩ := ih (p := i+1) tail (fun _ m => loc _ (List.mem_cons_of_mem _ m)) lt
    rw [left]
    subst i
    first | exact ⟨_,.erase gap rest⟩ | exact ⟨_,.write gap rest⟩

def unmark : ThorLocalSource.Name → ThorLocalSource.Name
  | .plain t valid => .plain t valid
  | .marked t _ valid => .plain t (by simp [valid])

def plain : Group → Group
  | .last x i => .last (unmark x) i
  | .more x i g => .more (unmark x) i (plain g)

theorem first (g) : (plain g).first = g.first := by
  cases g with | last n _ | more n _ _ => cases n <;> rfl

theorem others (g) : (plain g).others = g.others := by
  induction g with
  | last => rfl
  | more _ _ _ ih => simp only [plain,Group.others,first,ih]

theorem clean (g) : (plain g).marks = [] := by
  induction g with
  | last n _ => cases n <;> rfl
  | more n _ _ ih => cases n <;> simp [plain,Group.marks,unmark,Name.marks,ih]

theorem groupPatch (g : Group) {ts es us} (tail : Patch ts es us) :
    Patch (g.tokens ++ ts) (g.marks.map (fun i => (i,i+1,"")) ++ es)
      ((plain g).tokens ++ us) := by
  induction g with
  | last n j =>
    cases n with
    | plain => exact .keep _ (.keep _ tail)
    | marked => exact .keep _ (.drop _ (.keep _ tail))
  | more n j _ ih =>
    cases n with
    | plain => exact .keep _ (.keep _ ih)
    | marked => exact .keep _ (.drop _ (.keep _ ih))

def equals (sep : Option Token) := sep.map fun op => tok "=" op.pos
def separatorEdits (sep : Option Token) : List Edit :=
  sep.toList.filterMap fun op => if op.text == word ">" then some (op.pos,op.pos+1,"=") else none

theorem clausePatch {g ts ty sep vs last} (h : Clause {} g ts ty sep vs last) :
    ∃ us, Patch ts (separatorEdits sep) us ∧ Clause {} (plain g) us ty (equals sep) vs last := by
  cases h with
  | bare _ form => exact ⟨_,Patch.same _,.bare (clean _) form⟩
  | inferred i op kind args =>
    rcases kind with rfl|rfl
    · exact ⟨_,.keep _ (Patch.same _),.inferred i "=" (.inl rfl) args⟩
    · exact ⟨_,.set i (Patch.same _),.inferred i "=" (.inl rfl) args⟩
  | @explicit ts _ _ _ _ i op kind _ form args =>
    rcases kind with rfl|rfl
    · exact ⟨_,Patch.copy ts (.keep _ (Patch.same _)),.explicit i "=" (.inl rfl) (clean _) form args⟩
    · exact ⟨_,Patch.copy ts (.set i (Patch.same _)),.explicit i "=" (.inl rfl) (clean _) form args⟩


-- Each cleanup uses the site's address, never the value of the header
-- before a resize. A marker belongs to the name immediately to its left.
def oneOwner : ThorLocalSource.Name → List Id
  | .plain .. => []
  | .marked t .. => [(txt t,t.pos)]

def owners : Group → List Id
  | .last n _ => oneOwner n
  | .more n _ g => oneOwner n ++ owners g

def scanOwners : Tokens → List Id
  | x::op::tail =>
    if op.text == word "~" then
      (txt x,x.pos)::(match tail with
        | sep::rest => if sep.text == word "," then scanOwners rest else []
        | [] => [])
    else if op.text == word "," then scanOwners tail else []
  | _ => []

theorem captured (g : Group) (tail) : scanOwners (g.tokens ++ tail) = owners g := by
  induction g with
  | last n _ => cases n <;> rfl
  | more n _ g ih =>
    cases n with
    | plain => exact ih
    | marked t => exact congrArg ((txt t,t.pos) :: ·) ih

structure Output where
  code : Tokens
  saves : List Id
  defers : List Id
  file : Bytes

def printLocal (raw : Bytes) (ts : Tokens) (it : Item) : Option Output := do
  let es := editsOf it.tree
  let code ← rewrite ts es
  let file ← ThorInput.applyEdits raw 0 (es.map physical)
  let saved := scanOwners ts
  return ⟨code,saved,saved,file⟩

def tokensAt (raw : Bytes) (skip : Nat) : Option Tokens := do
  guard (raw.all (fun c => c < 256))
  let start := fileStart raw
  guard (start ≤ raw.length)
  let tokens ← ThorFrontLex.scan (raw.drop start) start
  return (continuations raw (join tokens)).drop skip

def compile (raw : Bytes) (skip n : Nat) (flag : Bool) : Option Output := do
  let ts ← tokensAt raw skip
  let (it,tail) ← statement (n+1) flag ts
  printLocal raw (ts.take (ts.length-tail.length)) it

theorem input {raw start before ts} (h : Source raw start (before ++ ts)) :
    tokensAt raw before.length = some ts := by
  obtain ⟨scanned,ops,lex,g,l⟩ := h.tokens
  obtain ⟨offset,len⟩ := fileOffset h.header
  have scannedEq : ThorFrontLex.scan (raw.drop start) start = some scanned := lexicalTotal lex
  simp only [tokensAt,h.bytes,offset,guard,len,ite_true,scannedEq,bind,pure,
    Option.bind_some,groupRead g]
  unfold continuations
  rw [lineRead l,List.drop_left]

-- Parse the output again. Accept only a plain declaration with no
-- remaining marker. Source locations on this stream refer to the original
-- bytes so symbols and literal facts can be compared without renumbering.
def target (ts : Tokens) (endAt : Token) (tail : Tokens) (n : Nat) (flag : Bool) :
    Option (Item × Tokens) := do
  let (it,rest) ← statement (n+1) flag (ts ++ endAt::tail)
  guard (editsOf it.tree).isEmpty
  return (it,rest)

structure Printed (raw : Bytes) (ts : Tokens) (it : Item) (out : Output) (item : Item)
    (cleanup : List Id) : Prop where
  tokens : Patch ts (editsOf it.tree) out.code
  bytes : Spliced raw 0 (editsOf it.tree) out.file
  captures : out.saves = cleanup
  deferred : out.defers = cleanup
  parsed : ∀ t, Stop t → ∀ tail n flag, target out.code t tail n flag = some (item,t::tail)
  identity : parts item.tree = parts it.tree

theorem emitClause {raw start before g ts ty sep vs last t tail}
    (src : Source raw start (before ++ ((g.tokens ++ ts) ++ t::tail)))
    (ord : Ordinary g.first) (h : Clause {} g ts ty sep vs last) (stop : Stop t) :
    ∃ out, (∀ n flag, compile raw before.length n flag = some out) ∧
      Printed raw (g.tokens ++ ts) (record g ty sep vs last) out
        (record (plain g) ty (equals sep) vs last) (owners g) := by
  obtain ⟨us,patch,body⟩ := clausePatch h
  have swap : Patch (g.tokens ++ ts) (editsOf (record g ty sep vs last).tree)
      ((plain g).tokens ++ us) := groupPatch g patch
  have order := sourceOrder src
  have loc : ∀ x ∈ g.tokens ++ ts, x.text ≠ [59] → Located raw x :=
    fun _ m => locations src (List.mem_append_right _ (List.mem_append_left _ m))
  obtain ⟨file,bytes⟩ := swap.splice (p := 0) order loc (fun _ _ => Nat.zero_le _)
  rw [List.drop_zero] at bytes
  refine ⟨⟨_,owners g,owners g,file⟩,?_,⟨swap,bytes,rfl,rfl,?_,?_⟩⟩
  · intro n flag
    have cut (xs ys : Tokens) : (xs ++ ys).take ((xs ++ ys).length - ys.length) = xs := by simp
    simp only [compile,input src,bind,Option.bind_some,read (.intro ord h) stop,
      cut,printLocal,swap.stream order,bytes.bytes,
      captured,Option.pure_def]
  · intro e term post n flag
    have ordinary : Ordinary (plain g).first := by rw [first]; exact ord
    have noEdits : editsOf (record (plain g) ty (equals sep) vs last).tree = [] := by
      cases sep <;> simp only [editsOf,record,clean] <;> rfl
    simp only [target,read (.intro ordinary body) term,bind,Option.bind_some,noEdits]
    rfl
  · simp only [partition,sourceParts,first,others]


-- The target first expands all result packs, then selects destination
-- types and zips them with names. No source observation is an input.
def odinSlots (a : Accepts) (ids : List Id) (hint : Option Ty) (ms : List Meaning) :
    Option (List Slot) := do
  if ms.isEmpty then
    let t ← hint
    return ids.zip (List.replicate ids.length t)
  let groups ← ms.mapM (results (ids.length == 2 && ms.length == 1))
  let tys ← groups.flatten.mapM (selectType a hint)
  guard (ids.length == tys.length)
  return ids.zip tys

theorem expandResults {flag ms ts} (h : Supplies flag ms ts) :
    ∃ groups, List.mapM (results flag) ms = some groups ∧ groups.flatten = ts := by
  induction h with
  | nil => exact ⟨[],rfl,rfl⟩
  | next ok _ ih =>
    obtain ⟨groups,eq,rfl⟩ := ih
    exact ⟨_::groups,by simp [List.mapM_cons,ok,eq],rfl⟩

theorem destinations {a hint ids ts slots} (h : Layout a hint ids ts slots) :
    ∃ tys, ts.mapM (selectType a hint) = some tys ∧ ids.length = tys.length ∧ ids.zip tys = slots := by
  induction h with
  | nil => exact ⟨[],rfl,rfl,rfl⟩
  | step sel _ ih =>
    obtain ⟨tys,eq,len,rfl⟩ := ih
    exact ⟨_::tys,by simp [List.mapM_cons,selectExact.mpr sel,eq],by simp [len],rfl⟩

theorem sameSlots {a ids hint ms slots} (h : Assignment a ids hint ms slots) :
    odinSlots a ids hint ms = some slots := by
  cases h with
  | zero =>
    rename_i t
    suffices ids.zip (List.replicate ids.length t) = ids.map (fun x => (x,t)) from congrArg some this
    induction ids with
    | nil => rfl
    | cons x xs ih => simp [List.replicate_succ,ih]
  | init supply types =>
    obtain ⟨groups,vals,rfl⟩ := expandResults supply
    obtain ⟨tys,eq,len,rfl⟩ := destinations types
    unfold wantsFlag at vals
    rw [len] at vals
    simp only [odinSlots,List.isEmpty_cons,Bool.false_eq_true,ite_false,vals,bind,Option.bind_some,
      eq,guard,len,beq_self_eq_true,ite_true,pure]

def elaborate (ops : Operators) (a : Accepts) (s : Scope) (item : Item) : Option Observation := do
  let p := parts item.tree
  let ts ← inferAll ops s p.annotation
  let hint ← hintOf (ts.map Fact.meaning)
  let vs ← inferAll ops s p.initializers
  let slots ← odinSlots a p.ids hint (vs.map Fact.meaning)
  let frame ← install s slots
  return ⟨ts,vs,hint,slots,frame⟩

theorem types {raw ts it out item cleanup ops a s o}
    (printed : Printed raw ts it out item cleanup)
    (h : Checks ops a s (parts it.tree) o) :
    elaborate ops a s item = some o := by
  rw [elaborate]
  simp only [printed.identity,(manyExact _ _ _ _).mpr h.annotation,h.typeOK,
    (manyExact _ _ _ _).mpr h.values,sameSlots h.selected,installExact.mpr h.installed,bind,
    Option.bind_some,Option.pure_def]


-- W includes all mutable state and the observable trace. V can contain
-- addresses, so equality here does not identify an alias with a copy.
-- A nonlocal exit retains all effects up to that operand and prevents
-- later evaluations. The tag can distinguish return, branch and trap.
inductive Result (W V : Type) where
  | ok (world : W) (values : List V)
  | leave (kind : Nat) (world : W)
  | diverge (trace : W)
  deriving DecidableEq, Repr

abbrev Eval (W V : Type) := Expr → W → Result W V
variable {W V A : Type}

def evaluate (f : Eval W V) : List Expr → W → Result W V
  | [], w => .ok w []
  | e::es, w =>
    match f e w with
    | .ok u xs => match evaluate f es u with
      | .ok v ys => .ok v (xs ++ ys)
      | .leave k v => .leave k v
      | .diverge z => .diverge z
    | .leave k u => .leave k u
    | .diverge z => .diverge z

-- Target pushes whole result packs in reverse order and only materializes
-- the parallel initialization vector after the last operand returns.
def machine (f : Eval W V) : List Expr → W → List V → Result W V
  | [], w, stack => .ok w stack.reverse
  | e::es, w, stack =>
    match f e w with
    | .ok u xs => machine f es u (xs.reverse ++ stack)
    | .leave k u => .leave k u
    | .diverge z => .diverge z

def prepend (acc : List V) : Result W V → Result W V
  | .ok w vs => .ok w (acc ++ vs)
  | .leave k w => .leave k w
  | .diverge z => .diverge z

theorem stackOrder {f g : Eval W V} {es : List Expr}
    (refines : ∀ e ∈ es, ∀ w, g e w = f e w) (w stack) :
    machine g es w stack = prepend stack.reverse (evaluate f es w) := by
  induction es generalizing w stack with
  | nil => simp [machine,prepend,evaluate]
  | cons e es ih =>
    rw [machine,evaluate,refines _ List.mem_cons_self]
    cases f e w with
    | leave | diverge => rfl
    | ok u xs =>
      dsimp only
      rw [ih (fun _ mem => refines _ (List.mem_cons_of_mem _ mem))]
      cases evaluate f es u <;> simp [prepend]

theorem exactEffects {f g : Eval W V} {es : List Expr}
    (refines : ∀ e ∈ es, ∀ w, g e w = f e w) (w) :
    machine g es w [] = evaluate f es w := by
  rw [stackOrder refines]
  cases evaluate f es w <;> rfl

-- Successful child evaluations must supply their declared arity. This
-- condition applies to one operand at a time, including optional results.
def Arity (ops : Operators) (s : Scope) (flag : Bool) (f : Eval W V) :=
  ∀ e fact ts w u xs, Typed ops s e fact → results flag fact.meaning = some ts →
    f e w = .ok u xs → xs.length = ts.length

theorem arities {ops s flag f es fs ts w u xs}
    (h : Arity (W := W) (V := V) ops s flag f)
    (typed : Many ops s es fs) (supply : Supplies flag (fs.map Fact.meaning) ts)
    (ok : evaluate f es w = .ok u xs) : xs.length = ts.length := by
  induction es generalizing fs ts w xs with
  | nil =>
    cases typed
    cases supply
    cases ok
    rfl
  | cons e es ih =>
    cases typed with | cons head rest =>
      cases supply
      rename_i val tail
      rw [evaluate] at ok
      cases step : f e w <;> rw [step] at ok <;> try contradiction
      rename_i v ys
      dsimp only at ok
      cases run : evaluate f es v <;> rw [run] at ok <;> try contradiction
      cases ok
      simp only [List.length_append,h _ _ _ _ _ _ head val step,ih rest tail run]

-- Destination conversion and zero initialization are the shared native
-- scalar/aggregate primitives. A blank consumes its result but has no
-- address, storage initialization or cleanup.
structure Values (V : Type) where
  zero : Ty → V
  coerce : Ty → V → V

abbrev Writes (V : Type) := List (Slot × V)

def assignOne (v : Values V) (slot : Slot) (x : Option V) : Option (Slot × V) :=
  if slot.1.1 == "_" then none else
    some (slot,match x with | none => v.zero slot.2 | some y => v.coerce slot.2 y)

def initSlots (v : Values V) : List Slot → List (Option V) → Option (Writes V)
  | [], [] => some []
  | slot::ss, x::xs => do
    let rest ← initSlots v ss xs
    return (assignOne v slot x).toList ++ rest
  | _, _ => none

def stores (v : Values V) (slots : List Slot) (xs : List (Option V)) : Option (Writes V) :=
  if slots.length == xs.length then some ((slots.zip xs).filterMap (fun p => assignOne v p.1 p.2))
  else none

theorem allStores (v : Values V) (slots xs) : stores v slots xs = initSlots v slots xs := by
  induction slots generalizing xs with
  | nil => cases xs <;> rfl
  | cons slot ss ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      rw [initSlots,← ih]
      simp only [stores,List.length_cons,beq_iff_eq,Nat.add_right_cancel_iff,List.zip_cons_cons]
      split <;> cases h : assignOne v slot x <;> simp [h]

theorem initializes {v : Values V} {slots : List Slot} {xs : List (Option V)} (len : xs.length = slots.length) :
    ∃ rows, initSlots v slots xs = some rows ∧
      rows.map Prod.fst = slots.filter (fun slot => slot.1.1 != "_") := by
  induction slots generalizing xs with
  | nil => cases xs with | nil => exact ⟨_,rfl,rfl⟩ | cons => contradiction
  | cons slot ss ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨rows,eq,shape⟩ := ih (Nat.succ.inj len)
      by_cases blank : slot.1.1 = "_" <;> simp [initSlots,assignOne,eq,blank,shape]


-- A private capture starts with the enclosing allocator. Explicit
-- constructor arguments may override it while the RHS runs. W carries
-- those observations, separately for every destination of a result pack.
structure Runtime (W V A : Type) where
  values : Values V
  ambient : W → A
  capturedAt : Id → W → Option A

abbrev Pending (A : Type) := List (Id × A)

def register (ids : List Id) (saved : List A) (pending : Pending A) : Option (Pending A) :=
  match ids,saved with
  | [],[] => some pending
  | x::xs,a::as => register xs as ((x,a)::pending)
  | _,_ => none

theorem scheduled (ids : List Id) (alloc : Id → A) (pending : Pending A) :
    register ids (ids.map alloc) pending =
      some ((ids.map (fun x => (x,alloc x))).reverse ++ pending) := by
  induction ids generalizing pending with
  | nil => rfl
  | cons x xs ih => simp [register,ih]

-- Deferred actions resolve the address against the final frame, so
-- replacing a header before scope exit also changes what is released.
def unwind (get : W → Id → V) (free : W → V → A → W) : Pending A → W → W
  | [], w => w
  | (x,a)::ps, w => unwind get free ps (free w (get w x) a)

theorem releaseOrder (get : W → Id → V) (free : W → V → A → W) (pending : Pending A)
    (i j : Id) (a b : A) (w : W) :
    unwind get free ((j,b)::(i,a)::pending) w =
      let w' := free w (get w j) b
      unwind get free pending (free w' (get w' i) a) := rfl

inductive Effect (W V A : Type) where
  | bind (w : W) (writes : Writes V) (pending : Pending A)
  | leave (kind : Nat) (w : W)
  | diverge (trace : W)
  deriving DecidableEq, Repr

def inputs (slots : List Slot) (bare : Bool) (xs : List V) : List (Option V) :=
  if bare then List.replicate slots.length none else xs.map some

def sourceRun (rt : Runtime W V A) (p : Parts) (slots : List Slot) (cleanup : List Id)
    (f : Eval W V) (w : W) (pending : Pending A) : Option (Effect W V A) :=
  match evaluate f p.initializers w with
  | .leave k u => some (.leave k u)
  | .diverge z => some (.diverge z)
  | .ok u xs => do
    let rows ← initSlots rt.values slots (inputs slots p.initializers.isEmpty xs)
    let actions := cleanup.map fun i => (i,(rt.capturedAt i u).getD (rt.ambient w))
    return .bind u rows (actions.reverse ++ pending)

def odinRun (rt : Runtime W V A) (out : Output) (item : Item) (o : Observation)
    (g : Eval W V) (w : W) (pending : Pending A) : Option (Effect W V A) :=
  let es := (parts item.tree).initializers
  let captures := out.saves.map fun i => (i, rt.ambient w)
  match machine g es w [] with
  | .leave k u => some (.leave k u)
  | .diverge z => some (.diverge z)
  | .ok u xs => do
    let rows ← stores rt.values o.slots (inputs o.slots es.isEmpty xs)
    let saved := captures.map fun (i,a) => (rt.capturedAt i u).getD a
    let ps ← register out.defers saved pending
    return .bind u rows ps

theorem behavior {raw ts it out item cleanup} (printed : Printed raw ts it out item cleanup)
    (rt : Runtime W V A) (o : Observation) (f g : Eval W V)
    (refines : ∀ e ∈ (parts it.tree).initializers, ∀ w, g e w = f e w) (w pending) :
    odinRun rt out item o g w pending =
      sourceRun rt (parts it.tree) o.slots cleanup f w pending := by
  simp only [odinRun,printed.identity,printed.captures,printed.deferred,exactEffects refines,
    sourceRun,List.map_map,Function.comp_def,allStores]
  cases evaluate f (parts it.tree).initializers w with
  | leave | diverge => rfl
  | ok u xs =>
    simp only [scheduled,bind,Option.bind_some]

theorem lengthOK {ops a s p o f w u xs}
    (typed : Checks ops a s p o)
    (h : Arity (W := W) (V := V) ops s (wantsFlag p.ids (o.valueFacts.map Fact.meaning)) f)
    (ok : evaluate f p.initializers w = .ok u xs) :
    (inputs o.slots p.initializers.isEmpty xs).length = o.slots.length := by
  have sel := typed.selected
  have vals := typed.values
  generalize p.initializers = es at vals ok ⊢
  generalize o.valueFacts = fs at vals sel h
  generalize o.hint = hint at sel
  generalize o.slots = slots at sel ⊢
  cases vals with
  | nil => simp [inputs]
  | cons head rest =>
    cases sel with
    | init supply types =>
      have n := arities h (.cons head rest) supply ok
      obtain ⟨ids,len,_⟩ := positional types
      have count := congrArg List.length ids
      simp only [List.length_map] at count
      simp [inputs,n,← len,count]

theorem totalExecution {ops a s p o f}
    (typed : Checks ops a s p o)
    (h : Arity (W := W) (V := V) ops s (wantsFlag p.ids (o.valueFacts.map Fact.meaning)) f)
    (rt : Runtime W V A) (cleanup w pending) :
    ∃ effect, sourceRun rt p o.slots cleanup f w pending = some effect := by
  rw [sourceRun]
  cases eq : evaluate f p.initializers w with
  | leave | diverge => exact ⟨_,rfl⟩
  | ok u xs =>
    obtain ⟨rows,init,_⟩ := initializes (v := rt.values) (lengthOK typed h eq)
    dsimp only
    rw [init]
    exact ⟨_,rfl⟩


-- Count actual target writes by the very same file/specialization/site
-- keys as the access proof. Initialization is a group operation. A visit
-- that reuses static storage runs neither the RHS nor a second cleanup.
open ThorLocalAccess (Life Ledger Store Admitted)

def writeKeys (life : Life) (unit : UnitId) (writes : Writes V) : Ledger :=
  writes.map (fun row => (life,unit,row.1.1.2))

theorem correspond {unit lock slots fs batch}
    (h : ThorLocalAccess.Packed unit lock slots fs batch)
    (life) :
    (slots.filter (fun slot => slot.1.1 != "_")).map (fun slot => (life,unit,slot.1.2)) =
      ThorLocalAccess.keys life batch := by
  induction h with
  | nil => rfl
  | skip _ ih => simpa using ih
  | keep ne _ _ ih => simp [ne,ThorLocalAccess.keys] at ih ⊢; exact ih

theorem writtenKeys {ops a l s st other p lock o batch f}
    (adm : Admitted ops a l s st other p lock o batch)
    (arity : Arity (W := W) (V := V) ops s (wantsFlag p.ids (o.valueFacts.map Fact.meaning)) f)
    (rt : Runtime W V A) {cleanup w pending u rows next}
    (ok : sourceRun rt p o.slots cleanup f w pending = some (.bind u rows next)) (life) :
    writeKeys life s.unit rows = ThorLocalAccess.keys life batch := by
  rw [sourceRun] at ok
  cases eq : evaluate f p.initializers w <;> rw [eq] at ok <;> try cases ok
  obtain ⟨result,init,shape⟩ := initializes (v := rt.values) (lengthOK adm.typed arity eq)
  dsimp only at ok
  rw [init] at ok
  cases ok
  obtain ⟨_,_,pack⟩ := adm.origins
  have corr := correspond pack life
  rw [← shape,List.map_map] at corr
  exact corr

def enterLocal (life : Life) (batch : Store) (past : Ledger) (w : W) (pending : Pending A)
    (run : Unit → Option (Effect W V A)) : Option (Effect W V A × Ledger) := do
  let (fresh,after) ← ThorLocalAccess.visit life batch past
  if !fresh then return (.bind w [] pending,past)
  match ← run () with
  | .bind u rows actions => return (.bind u rows actions,after)
  | .leave k u => return (.leave k u,past)
  | .diverge z => return (.diverge z,past)

theorem staticReuse {batch past after}
    (ok : ThorLocalAccess.introduce .persistent batch past = some after)
    (w : W) (pending : Pending A) (run : Unit → Option (Effect W V A)) :
    enterLocal .persistent batch after w pending run = some (.bind w [] pending,after) := by
  rw [enterLocal,ThorLocalAccess.staticReentry ok]
  rfl

theorem oncePerLifetime {raw ts it out item cleanup ops a l s st other lock o batch f g}
    (printed : Printed raw ts it out item cleanup)
    (adm : Admitted ops a l s st other (parts it.tree) lock o batch)
    (arity : Arity (W := W) (V := V) ops s
      (wantsFlag (parts it.tree).ids (o.valueFacts.map Fact.meaning)) f)
    (rt : Runtime W V A) (refines : ∀ e ∈ (parts it.tree).initializers, ∀ w, g e w = f e w)
    {w pending u rows next life past after x i t}
    (new : ThorLocalAccess.introduce life batch past = some after)
    (ok : odinRun rt out item o g w pending = some (.bind u rows next))
    (slot : ((x,i),t) ∈ o.slots) (named : x ≠ "_") :
    (life,s.unit,i) ∉ past ∧ (writeKeys life s.unit rows).count (life,s.unit,i) = 1 ∧
      after = writeKeys life s.unit rows ++ past := by
  rw [behavior printed rt o f g refines] at ok
  rw [writtenKeys adm arity rt ok]
  obtain ⟨fresh,count⟩ := ThorLocalAccess.once adm slot named new
  simp only [ThorLocalAccess.introduce] at new
  split at new
  · cases new
    simp [List.count_append,List.count_eq_zero_of_not_mem fresh] at count
    exact ⟨fresh,count,rfl⟩
  · contradiction

-- Single-use contract: a proof about each expression in the old
-- environment suffices. It need not establish any declaration-level
-- property such as the order, number or destinations of stores.
structure Preservation (raw : Bytes) (ts : Tokens) (it : Item) (out : Output) (item : Item)
    (cleanup : List Id) (ops : Operators) (a : Accepts) (s : Scope) (o : Observation) : Prop where
  printed : Printed raw ts it out item cleanup
  checked : elaborate ops a s item = some o
  execution : ∀ (W V A : Type) (rt : Runtime W V A) (f g : Eval W V),
    Arity ops s (wantsFlag (parts it.tree).ids (o.valueFacts.map Fact.meaning)) f →
    (∀ e ∈ (parts it.tree).initializers, ∀ w, g e w = f e w) → ∀ w pending,
    ∃ effect, sourceRun rt (parts it.tree) o.slots cleanup f w pending = some effect ∧
      odinRun rt out item o g w pending = some effect

theorem preserve {raw ts it out item cleanup ops a s o}
    (printed : Printed raw ts it out item cleanup)
    (h : Checks ops a s (parts it.tree) o) :
    Preservation raw ts it out item cleanup ops a s o := by
  refine ⟨printed,types printed h,?_⟩
  intro W V A rt f g arity refines w pending
  obtain ⟨effect,run⟩ := totalExecution h arity rt cleanup w pending
  exact ⟨effect,run,(behavior printed rt o f g refines w pending).trans run⟩

theorem fromSource {raw start before ts t tail}
    (src : Source raw start (before ++ (ts ++ t::tail))) (written : Written ts) (stop : Stop t)
    {ops a l s st other n flag o batch}
    (checked : ThorLocalAccess.readLocal ops a l s st other raw before.length n flag = some (o,batch)) :
    ∃ it sep g ty vs last out item, Declaration {} ts it sep ∧ it = record g ty sep vs last ∧
      Anchored raw it.tree ∧ (∀ depth mode, compile raw before.length depth mode = some out) ∧
      Admitted ops a l s st other (parts it.tree) (ThorLocalAccess.frozen it) o batch ∧
      Preservation raw ts it out item (owners g) ops a s o := by
  obtain ⟨it,sep,dec,anchor,rd⟩ := total src written stop
  rw [ThorLocalAccess.readLocal,rd n flag,Option.bind_some,ThorLocalAccess.admitExact] at checked
  cases dec with
  | @intro rhs ty sep vs last g ord body =>
    obtain ⟨out,run,printed⟩ := emitClause src ord body stop
    exact ⟨_,_,_,_,_,_,_,_,.intro ord body,rfl,anchor,run,checked,preserve printed checked.typed⟩


-- Mixed RHSs. A result at index j belongs after ALL preceding results,
-- regardless of the number of expressions or discarded destinations.
theorem position {pre : List (List V)} {group : List V} {post : List (List V)} {j v}
    (hit : group[j]? = some v) :
    (pre ++ group::post).flatten[pre.flatten.length+j]? = some v := by
  rw [List.flatten_append,List.flatten_cons,List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).choose,hit]

theorem storedPosition {ss : List Slot} {xs : List V} {i : Nat} {slot : Slot} {value rows}
    (v : Values V) (name : slot.1.1 ≠ "_") (atSlot : ss[i]? = some slot)
    (atInput : xs[i]? = some value) (ok : stores v ss (xs.map some) = some rows) :
    (slot,v.coerce slot.2 value) ∈ rows := by
  rw [allStores] at ok
  induction ss generalizing xs i rows with
  | nil => simp at atSlot
  | cons d ds ih =>
    cases xs with
    | nil => simp at atInput
    | cons x xs =>
      simp only [List.map_cons,initSlots,bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq] at ok
      obtain ⟨tail,rest,rfl⟩ := ok
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at atSlot atInput
        subst d x
        exact List.mem_append_left _ (by simp [assignOne,name])
      | succ i => exact List.mem_append_right _ (ih atSlot atInput rest)

theorem mixed {pre : List (List V)} {group : List V} {post : List (List V)} {j value slot rows}
    {ss : List Slot} (v : Values V) (hit : group[j]? = some value)
    (dest : ss[pre.flatten.length+j]? = some slot) (name : slot.1.1 ≠ "_")
    (ok : stores v ss ((pre ++ group::post).flatten.map some) = some rows) :
    (slot,v.coerce slot.2 value) ∈ rows :=
  storedPosition v name dest (position hit) ok

-- Compose the local theorem with a continuation that can observe every
-- value, write address, effect and allocator, including on a nonlocal exit.
-- The two continuations can themselves be different implementations.
theorem compose {raw ts it out item cleanup ops a s o}
    (h : Preservation raw ts it out item cleanup ops a s o)
    (rt : Runtime W V A) (f g : Eval W V)
    (arity : Arity ops s (wantsFlag (parts it.tree).ids (o.valueFacts.map Fact.meaning)) f)
    (child : ∀ e ∈ (parts it.tree).initializers, ∀ w, g e w = f e w)
    (w pending life store past) {B : Type}
    (left right : Option (Effect W V A × Ledger) → B) (cont : ∀ x, left x = right x) :
    left (enterLocal life store past w pending (fun _ =>
      sourceRun rt (parts it.tree) o.slots cleanup f w pending)) =
    right (enterLocal life store past w pending (fun _ =>
      odinRun rt out item o g w pending)) := by
  obtain ⟨effect,src,tgt⟩ := h.execution W V A rt f g arity child w pending
  rw [cont,src,tgt]


-- A cleanup directive cannot attach to a discard, the preceding
-- declaration or an outer shadow. The identity includes the source
-- location even when two distinct blocks use the same spelling.
theorem ownerName (g : Group) {x i} (mem : (x,i) ∈ owners g) :
    (x,i) ∈ (g.first :: g.others).map (fun t => (txt t,t.pos)) ∧ x ≠ "_" := by
  have valid {t} (ok : isName t = true) : txt t ≠ "_" := by
    intro eq
    simp [isName,eq] at ok
  induction g with
  | last n =>
    cases n with
    | plain => contradiction
    | marked t _ ok =>
      simp only [owners,oneOwner,List.mem_singleton] at mem
      cases mem
      exact ⟨List.mem_cons_self,valid ok⟩
  | more n _ _ ih =>
    rcases List.mem_append.mp mem with here|rest
    · cases n with
      | plain => contradiction
      | marked t _ ok =>
        simp only [oneOwner,List.mem_singleton] at here
        cases here
        exact ⟨List.mem_cons_self,valid ok⟩
    · exact ⟨List.mem_cons_of_mem _ (ih rest).1,(ih rest).2⟩

theorem slotIds {a ids hint ms slots} (h : Assignment a ids hint ms slots) :
    slots.map Prod.fst = ids := by
  cases h with
  | zero => simp [List.map_map,Function.comp_def]
  | init _ layout => exact (positional layout).1

theorem cleanupBinding {raw ts g ty sep vs last out item ops a s o x i}
    (h : Preservation raw ts (record g ty sep vs last) out item (owners g) ops a s o)
    (typed : Checks ops a s (sourceParts g ty vs) o)
    (action : (x,i) ∈ out.defers) :
    x ≠ "_" ∧ ∃ t, ((x,i),t) ∈ o.slots ∧ resolve o.after x = some (localSymbol s.unit i t) := by
  rw [h.printed.deferred] at action
  obtain ⟨name,keep⟩ := ownerName g action
  change (x,i) ∈ (sourceParts g ty vs).ids at name
  rw [← slotIds typed.selected] at name
  obtain ⟨⟨id,t⟩,mem,eq⟩ := List.mem_map.mp name
  cases eq
  exact ⟨keep,t,mem,(installed typed.installed mem keep).1⟩

end ThorLocalEmission
