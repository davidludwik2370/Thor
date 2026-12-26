import ThorLocalEmission
import ThorLocalPlan

/- Core 8.1f. A native declaration is represented at the parser wire,
   the typed occurrence interface and the source-map boundary. Keep
   compiler decisions separate from observed packets and rendered files. -/
namespace ThorLocalNative
open ThorLocalPlan ThorFrontGrammar ThorFrontParse ThorLocalSource ThorLocalTyping
open ThorLocalEmission
open ThorLocalAccess (Store LayoutOf Summaries Admitted)
open ThorIndexFrontend (Wire)
open ThorIndexRoute (Span)
open ThorInput (Bytes Token Tokens word)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem installed :
    (include_str "../frontend/parser/local_plan.odin") = odin ∧
    (include_str "../rust/src/local_plan.rs") = rust := by decide +kernel

-- Parser events are keyed by the start of the identifier, even with trivia
-- between a name and its marker. The edit alone would lose this association.
abbrev Owner := Id × Span
def markers : Tokens → List Owner
  | x::op::rest =>
    if op.text == word "~" then
      ((txt x,x.pos),extent op)::(match rest with
        | sep::xs => if sep.text == word "," then markers xs else []
        | [] => [])
    else if op.text == word "," then markers rest else []
  | _ => []

def markEdits (ms : List Owner) : List Edit :=
  ms.map fun (_,i,j) => (i,j,ThorLocalPlan.marker)

theorem events (g : Group) tail :
    (markers (g.tokens ++ tail)).map Prod.fst = owners g ∧
    markEdits (markers (g.tokens ++ tail)) = g.marks.map (fun i => (i,i+1,"")) := by
  induction g with
  | last x _ => cases x <;> exact ⟨rfl,rfl⟩
  | more x _ g ih =>
    cases x with
    | plain => exact ih
    | marked => exact ⟨congrArg (_ :: ·) ih.1, congrArg (_ :: ·) ih.2⟩

def separator (op : Token) : Sep :=
  if op.text == word ">" then .gt else if op.text == word ":" then .colon else .eq

def changes (sep : Option Token) : List Edit :=
  sep.toList.filterMap fun op =>
    (policy (separator op)).change.map (fun s => (op.pos,finish op,s))

theorem decisions {g ts ty sep vs last} (h : Clause {} g ts ty sep vs last) (rest) :
    sep.all (fun t => (policy (separator t)).localDecl) = true ∧
    sep.any (fun t => (policy (separator t)).frozen) =
      ThorLocalAccess.frozen (record g ty sep vs last) ∧
    markEdits (markers (g.tokens ++ rest)) ++ changes sep =
      editsOf (record g ty sep vs last).tree := by
  rw [(events g rest).2,ThorLocalAccess.marker]
  cases h with
  | inferred i op kind _ | explicit i op kind _ _ _ =>
    rcases kind with rfl|rfl <;> exact ⟨rfl,rfl,rfl⟩
  | bare => exact ⟨rfl,rfl,rfl⟩

-- Each named slot is represented by its actual identifier row in the
-- preorder export. Blanks still consume one row. A declaration row precedes
-- its names and all type and value children follow them.
def nameRows (ids : Tokens) (p : Nat) : Wire :=
  ids.map fun t => ⟨"Ident",extent t,some p,txt t,"",0,⟨[],[]⟩⟩

theorem namesFirst (ids : Tokens) (rest : List Tree) (i p) :
    forest (ids.map nameTree ++ rest) i p =
      nameRows ids p ++ forest rest (i+ids.length) p := by
  induction ids generalizing i with
  | nil => simp [nameRows]
  | cons t ts ih =>
    simp only [List.map_cons,List.cons_append,forest,nameTree,build,emit,List.length_cons,
      List.length_nil,List.nil_append]
    change _ :: forest (ts.map nameTree ++ rest) (i+1) p = _
    rw [ih,show i+1+ts.length = i+(ts.length+1) by omega]
    rfl

theorem layout (g : Group) ty sep vs last base parent :
    ∃ root tail, emit (record g ty sep vs last).tree base parent =
      root :: (nameRows (g.first::g.others) base ++ tail) := by
  simp only [record,emit,List.append_assoc]
  rw [namesFirst]
  exact ⟨_,_,rfl⟩

def indexOf (base : Nat) (ids : List Id) (id : Id) :=
  base + 1 + ids.idxOf id

theorem indexExact {ids : List Id} (unique : ids.Nodup)
    {i x} (atSlot : ids[i]? = some x) (base) :
    indexOf base ids x = base+1+i := by
  unfold indexOf
  congr 1
  obtain ⟨h,rfl⟩ := List.getElem?_eq_some_iff.mp atSlot
  exact unique.idxOf_getElem i h

-- Count emitted values (not expressions) before the current call.
def widths (o : Observation) :=
  let flag := o.slots.length == 2 && o.valueFacts.length == 1
  o.valueFacts.map fun f => ((results flag f.meaning).getD []).length

theorem extentOfPack {flag ms ts} (sup : Supplies flag ms ts) :
    (ms.map (fun m => ((results flag m).getD []).length)).sum = ts.length := by
  induction sup with
  | nil => rfl
  | next r _ ih => simp [r,ih]

theorem assignmentWidths {a ids hint m ms slots} (h : Assignment a ids hint (m::ms) slots) :
    ((m::ms).map fun m => ((results (wantsFlag ids (m::ms)) m).getD []).length).sum = ids.length := by
  cases h with
  | init sup lay => exact (extentOfPack sup).trans (positional lay).2.1.symm

theorem allPositions {ops a s p o} (h : Checks ops a s p o) (init : o.valueFacts ≠ []) :
    (positions (widths o)).length = o.slots.length := by
  have ids := slotIds h.selected
  have same : o.slots.length = p.ids.length := by rw [← ids,List.length_map]
  rw [size]
  have val := h.selected
  cases e : o.valueFacts with
  | nil => contradiction
  | cons f fs =>
    rw [e,List.map_cons] at val
    have total := assignmentWidths val
    simpa only [widths,same,e,wantsFlag,List.map_cons,List.length_cons,List.length_map,
      List.map_map,Function.comp_def] using total

theorem producer {pre : List (List V)} {group : List V} {post : List (List V)}
    {j value slot rows} {ss : List Slot} (v : Values V) (hit : group[j]? = some value)
    (dest : ss[pre.flatten.length+j]? = some slot) (name : slot.1.1 ≠ "_")
    (ok : stores v ss ((pre ++ group::post).flatten.map some) = some rows) :
    (positions ((pre ++ group::post).map List.length))[pre.flatten.length+j]? =
      some (pre.length,j) ∧ (slot,v.coerce slot.2 value) ∈ rows := by
  refine ⟨?_,mixed v hit dest name ok⟩
  rw [List.map_append,List.map_cons,← packs pre 0, size,atResult _ _ _ (List.getElem?_eq_some_iff.mp hit).choose]
  simp

-- Observe every wire row, including parents, role and group edges. Keep
-- the two independent parser side tables and Rust's decoded lock bit.
structure ParserReport where
  rows : Wire
  separators : List Separator
  edits : List Edit
  ownerRows : List Separator
  immutables : List Span
  mutableName : Bool
  frozen : Bool
  deriving DecidableEq, Repr

def parserReport (base : Nat) (parent : Option Nat) (ts : Tokens) (it : Item) : ParserReport :=
  match it.tree with
  | .node r _ _ d =>
    let lock := ThorLocalAccess.frozen it
    ⟨emit it.tree base parent,d.separators,d.edits,
     (markers ts).map (fun x => (x.1.2,x.2)),if lock then [r.span] else [],d.mutableName,lock⟩

def recorded (s : Span) (first : Nat) (sep : Option Token) (ms : List Owner)
    (rows : Wire) : ParserReport :=
  let lock := sep.any (fun t => (policy (separator t)).frozen)
  ⟨rows,sep.toList.map (fun t => (first,t.pos,t.pos+1)),markEdits ms ++ changes sep,
   ms.map (fun x => (x.1.2,x.2)),if lock then [s] else [],
   sep.all (fun t => (policy (separator t)).localDecl),lock⟩

theorem parser {g ts ty sep vs last} (h : Clause {} g ts ty sep vs last) (base parent) :
    parserReport base parent (g.tokens ++ ts) (record g ty sep vs last) =
    recorded (g.first.pos,last.span.2) g.first.pos sep (markers (g.tokens ++ ts))
      (emit (record g ty sep vs last).tree base parent) := by
  obtain ⟨var,lock,edits⟩ := decisions h ts
  unfold recorded
  rw [var,lock,edits]
  rfl

-- The resolver interface records the actual declaration and slot numbers,
-- including gaps occupied by '_'. No use can be satisfied by a later
-- same-spelled declaration. External names come from the per-file interface.
structure Resolution where
  bindings : List (Nat × String × Nat × Nat × String)
  reads : List (Nat × Nat)
  deriving DecidableEq, Repr

def resolved (base : Nat) (s : Scope) (o : Observation) : Resolution :=
  ⟨o.slots.zipIdx.filterMap fun (((name,pos),t),i) =>
     if name == "_" then none else some (pos,name,base,i,ThorFrontInfer.render t),
   (uses o).filterMap fun u =>
     if u.binding.1.1 = s.unit then some (u.occurrence.2,u.binding.1.2) else none⟩

theorem localBinding {base s o pos x i ty} (h : o.slots[i]? = some ((x,pos),ty))
    (keep : x ≠ "_") :
    (pos,x,base,i,ThorFrontInfer.render ty) ∈ (resolved base s o).bindings := by
  refine List.mem_filterMap.mpr ⟨(((x,pos),ty),i),?_,by simp [keep]⟩
  obtain ⟨bound,eq⟩ := List.getElem?_eq_some_iff.mp h
  exact List.mem_iff_getElem.mpr ⟨i,by simpa,by simp [eq]⟩

theorem occurrence {ops a s p o} (h : Checks ops a s p o)
    {site dest base} (atUse : (site,dest) ∈ (resolved base s o).reads) :
    ∃ u ∈ uses o, u.occurrence.2 = site ∧ u.binding.1 = (s.unit,dest) ∧
      resolve s u.occurrence.1 = some u.binding := by
  obtain ⟨u,mem,hit⟩ := List.mem_filterMap.mp atUse
  split at hit
  · rename_i same
    simp only [Option.some.injEq,Prod.mk.injEq] at hit
    refine ⟨u,mem,hit.1,Prod.ext same hit.2,?_⟩
    exact nearest.mpr ((previous h).targets u mem)
  · contradiction

structure Context where
  base : Nat
  parent : Option Nat
  stem : String
  deriving DecidableEq

structure Action where
  id : Id
  row : Nat
  deriving DecidableEq, Repr

def actions (base : Nat) (ids cleanup : List Id) : List Action :=
  cleanup.map fun x => ⟨x,indexOf base ids x⟩

def Action.variableName (c : Context) (a : Action) :=
  ThorLocalPlan.variableName c.stem a.row

def bytes (s : String) : Bytes := s.toUTF8.data.toList.map UInt8.toNat
def syntaxOf (c : Context) (t : Template) (a : Action) :=
  bytes (render t (c.stem ++ "scoped") (a.variableName c) a.id.1)

def wrap (c : Context) (ops : List Action) (xs : Bytes) :=
  ops.foldl (fun e a => syntaxOf c capture a ++ e ++ syntaxOf c close a) xs

-- The wrapper evaluates its operand once, even when several destinations
-- use a single allocator argument. Record inside-out effects separately.
inductive Call where
  | child
  | save (a : Action) (inner : Call)

def nest (ops : List Action) := ops.foldl (fun e a => Call.save a e) .child
def code (c : Context) (xs : Bytes) : Call → Bytes
  | .child => xs
  | .save a inner => syntaxOf c capture a ++ code c xs inner ++ syntaxOf c close a

theorem wrapping (c : Context) (xs : Bytes) (ops : List Action) :
    code c xs (nest ops) = wrap c ops xs := by
  suffices ∀ inner, code c xs (ops.foldl (fun e a => Call.save a e) inner) =
      wrap c ops (code c xs inner) from this .child
  induction ops with
  | nil => intro; rfl
  | cons a rest ih => intro inner; exact ih (.save a inner)

def perform (save : W → Action → A → W) (arg : W → Result W A) (w : W) : Call → Result W A
  | .child => arg w
  | .save a inner =>
    match perform save arg w inner with
    | .ok u [v] => .ok (save u a v) [v]
    | r => r

theorem oneArgument (save : W → Action → A → W) (arg : W → Result W A) (w : W)
    (ops : List Action) :
    perform save arg w (nest ops) =
      match arg w with
      | .ok u [v] => .ok (ops.foldl (fun z a => save z a v) u) [v]
      | r => r := by
  suffices ∀ inner, perform save arg w (ops.foldl (fun e a => Call.save a e) inner) =
      match perform save arg w inner with
      | .ok u [v] => .ok (ops.foldl (fun z a => save z a v) u) [v]
      | r => r from this .child
  induction ops with
  | nil => intro inner; simp only [List.foldl_nil]; split <;> first | assumption | rfl
  | cons a rest ih =>
    intro inner
    rw [List.foldl_cons,ih,perform]
    cases perform save arg w inner with
    | ok u vs =>
      match vs with
      | [] | [_] | _::_::_ => rfl
    | leave | diverge => rfl

-- Decorate the already spliced binding. Spans here are byte positions in
-- the plain output. Owner slots are recovered from origin, never supplied
-- as an unchecked list of allocator names.
abbrev Argument := Nat × Span
-- A dynamic array or map owns its allocator in its header. Expand
-- distinct aliases before deciding, independently for each result slot.
def selfStored : ThorFrontInfer.Ty → Bool
  | .nominal _ inner => selfStored inner
  | .wrap "[dynamic]" _ | .mapOf _ _ => true
  | _ => false

def routed (o : Observation) (ops : List Action) (i : Nat) : List Action :=
  let ids := o.slots.map Prod.fst
  let layout := positions (widths o)
  ops.filter fun a =>
    let j := ids.idxOf a.id
    (layout[j]?).any (fun src => src.1 == i) &&
      (o.slots[j]?).any (fun slot => !selfStored slot.2)

theorem route {o : Observation} {ops : List Action} {a i j t}
    (h : (positions (widths o))[(o.slots.map Prod.fst).idxOf a.id]? = some (i,j))
    (slot : o.slots[(o.slots.map Prod.fst).idxOf a.id]? = some (a.id,t)) (k) :
    a ∈ routed o ops k ↔ a ∈ ops ∧ i = k ∧ selfStored t = false := by
  simp [routed,h,slot]

def body (c : Context) (o : Observation) (ops : List Action) (file : Bytes) :
    Nat → Nat → List Argument → Bytes
  | i,j,[] => (file.drop i).take (j-i)
  | i,j,(slot,a,b)::rest =>
    (file.drop i).take (a-i) ++ wrap c (routed o ops slot) ((file.drop a).take (b-a)) ++
    body c o ops file b j rest

def decorate (c : Context) (o : Observation) (args : List Argument)
    (extent : Span) (out : Output) : Bytes :=
  let ids := o.slots.map Prod.fst
  let saves := actions c.base ids out.saves
  let ends := actions c.base ids out.defers
  let beginAt := extent.1
  let endAt := extent.2 - saves.length
  if saves.isEmpty && ends.isEmpty then out.file else
    out.file.take beginAt ++ saves.flatMap (syntaxOf c setup) ++
    body c o saves out.file beginAt endAt args ++ ends.flatMap (syntaxOf c release) ++
    out.file.drop endAt

theorem ordinary {out : Output} (hs : out.saves = []) (hd : out.defers = [])
    (c o args extent) : decorate c o args extent out = out.file := by
  simp [decorate,actions,hs,hd]

theorem sequence (base ids xs) : (actions base ids xs).map Action.id = xs := by
  simp [actions,List.map_map,Function.comp_def]

theorem deferred {raw ts it out item cleanup ops a s o}
    (h : Preservation raw ts it out item cleanup ops a s o) (base) :
    (actions base (o.slots.map Prod.fst) out.defers).map Action.id = cleanup ∧
    (actions base (o.slots.map Prod.fst) out.saves).map Action.id = cleanup := by
  rw [sequence,sequence,h.printed.captures,h.printed.deferred]
  exact ⟨rfl,rfl⟩


-- A factory contract gives the allocator parameter number at a resolved
-- declaration site. It cannot nominate a target byte position or an owner.
abbrev Factories := List (Site × Nat)
def region : Expr → Option Span
  | .ref (name,p) => some (p,p+(bytes name).length)
  | .form (.op _ _ span) _ => some span
  | _ => none

def allocatorSite (s : Scope) (contracts : Factories) : Expr → Option Span
  | .form (.op "Paren" _ _) [inner] => allocatorSite s contracts inner
  | .form (.op "Call" _ _) (.ref (name,_)::actuals) => do
      let callee ← resolve s name
      let i ← contracts.lookup callee.1
      region (← actuals[i]?)
  | _ => none

theorem selected {s contracts name site args op pos span}
    (h : allocatorSite s contracts (.form (.op "Call" op pos) (.ref (name,site)::args)) =
      some span) :
    ∃ callee i arg, Nearest name (visible s) callee ∧ contracts.lookup callee.1 = some i ∧
      args[i]? = some arg ∧ region arg = some span := by
  simp only [allocatorSite,bind,Option.bind_eq_some_iff] at h
  obtain ⟨v,r,i,c,e,a,b⟩ := h
  exact ⟨v,i,e,nearest.mp r,c,a,b⟩

def arguments (s : Scope) (contracts : Factories) (it : Item) (drop : Nat) : List Argument :=
  (parts it.tree).initializers.zipIdx.filterMap fun (e,i) =>
    (allocatorSite s contracts e).map fun (a,b) => (i,a-drop,b-drop)

structure Native where
  packet : ParserReport
  resolver : Resolution
  output : Output
  item : Item
  obs : Observation
  batch : Store

-- Small-step interface of the dispatch path. Use the packet's edits and
-- the independent marker events, rather than calling the 8.1e printer.
def lower (ops : Operators) (a : Accepts) (l : LayoutOf) (s : Scope) (st : Store)
    (other : Summaries) (raw : Bytes) (skip : Nat) (c : Context) : Option Native := do
  let stream ← tokensAt raw skip
  let (it,tail) ← statement 1 false stream
  let ts := stream.take (stream.length-tail.length)
  let packet := parserReport c.base c.parent ts it
  let (o,batch) ← ThorLocalAccess.admit ops a l s st other it
  let code ← rewrite ts packet.edits
  let file ← ThorInput.applyEdits raw 0 (packet.edits.map physical)
  let ids := (markers ts).map Prod.fst
  return ⟨packet,resolved c.base s o,⟨code,ids,ids,file⟩,it,o,batch⟩

structure Correct (raw : Bytes) (ts : Tokens) (ops : Operators) (a : Accepts)
    (l : LayoutOf) (s : Scope) (st : Store) (other : Summaries) (c : Context) (p : Native) : Prop where
  wire : p.packet = parserReport c.base c.parent ts p.item
  links : p.resolver = resolved c.base s p.obs
  admitted : Admitted ops a l s st other (parts p.item.tree) (ThorLocalAccess.frozen p.item) p.obs p.batch
  preserved : ∃ dst, Preservation raw ts p.item p.output dst ((markers ts).map Prod.fst) ops a s p.obs

theorem produced {raw start before ts t tail it sep ops a l s st other o batch}
    (src : Source raw start (before ++ (ts ++ t::tail))) (dec : Declaration {} ts it sep)
    (stop : Stop t)
    (h : Admitted ops a l s st other (parts it.tree) (ThorLocalAccess.frozen it) o batch)
    (c : Context) :
    ∃ p, lower ops a l s st other raw before.length c = some p ∧
      p.item = it ∧ p.obs = o ∧ p.batch = batch ∧ Correct raw ts ops a l s st other c p := by
  cases dec with
  | @intro rhs ty sep vs last g ord body =>
    obtain ⟨out,_,printed⟩ := emitClause src ord body stop
    have useIds := (events g rhs).1
    have order := sourceOrder src
    let it := record g ty sep vs last
    refine ⟨⟨parserReport c.base c.parent (g.tokens ++ rhs) it,resolved c.base s o,
      out,it,o,batch⟩,?_,rfl,rfl,rfl,⟨rfl,rfl,h,record (plain g) ty (equals sep) vs last,?_⟩⟩
    · have cut (xs ys : Tokens) : (xs ++ ys).take ((xs ++ ys).length - ys.length) = xs := by simp
      have edits : (parserReport c.base c.parent (g.tokens ++ rhs) it).edits = editsOf it.tree := rfl
      have recOut : Output.mk out.code (owners g) (owners g) out.file = out := by
        rw [← printed.captures]
        congr 1
        exact printed.captures.trans printed.deferred.symm
      simp only [lower,input src,bind,Option.bind_some,ThorLocalSource.read (.intro ord body) stop,
        cut,ThorLocalAccess.admitExact.mpr h,useIds]
      simp only [it] at edits recOut ⊢
      rw [edits,printed.tokens.stream order,printed.bytes.bytes]
      simp only [Option.bind_some,Option.pure_def,recOut]
    · rw [useIds]
      exact preserve printed h.typed

theorem invalid {raw start before ts t tail it sep ops a l s st other}
    (src : Source raw start (before ++ (ts ++ t::tail))) (dec : Declaration {} ts it sep)
    (stop : Stop t) (h : ∀ o batch, ¬ Admitted ops a l s st other (parts it.tree)
      (ThorLocalAccess.frozen it) o batch) (c : Context) :
    lower ops a l s st other raw before.length c = none := by
  have fail : ThorLocalAccess.admit ops a l s st other it = none := by
    cases res : ThorLocalAccess.admit ops a l s st other it with
    | none => rfl
    | some pair => exact False.elim (h _ _ (ThorLocalAccess.admitExact.mp res))
  simp only [lower,input src,bind,Option.bind_some,ThorLocalSource.read dec stop,fail,Option.bind_none]

-- Exact re-reading of physical bytes. Restore source coordinates only
-- *after* checking every target lexeme, its order and the boundary. This
-- avoids treating post-erasure offsets as original declaration sites.
def rebase : Tokens → Tokens → Option Tokens
  | [],[] => some []
  | fromTok::xs,toTok::ys => do
    guard (fromTok.text = toTok.text)
    return {toTok with pos := fromTok.pos} :: (← rebase xs ys)
  | _,_ => none

theorem rebased {xs ys zs} (h : rebase xs ys = some zs) :
    zs = xs ∧ ys.map Token.text = xs.map Token.text := by
  induction xs generalizing ys zs with
  | nil => cases ys <;> simp_all [rebase]
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      simp only [rebase,guard,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
      obtain ⟨_,ok,tail,ht,rfl⟩ := h
      split at ok
      · rename_i eq
        obtain ⟨rfl,rest⟩ := ih ht
        simp [← eq,rest]
      · contradiction

def reread (out : Output) (skip : Nat) : Option (Tokens × Token × Tokens) := do
  let all ← tokensAt out.file skip
  let t::tail := all.drop out.code.length | none
  guard (t.text == word ";" || t.text == word "}")
  let xs ← rebase out.code (all.take out.code.length)
  return (xs,t,tail)

theorem parsedAgain {raw ts it out item cleanup skip xs t tail}
    (printed : Printed raw ts it out item cleanup)
    (h : reread out skip = some (xs,t,tail)) (n flag) :
    target xs t tail n flag = some (item,t::tail) := by
  simp only [reread,bind,Option.bind_eq_some_iff] at h
  obtain ⟨tokens,_,h⟩ := h
  split at h
  · simp only [guard,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
    obtain ⟨_,ok,us,eq,hit⟩ := h
    cases hit
    have same := (rebased eq).1
    subst xs
    split at ok
    · apply printed.parsed
      rename_i term
      simp only [Bool.or_eq_true,beq_iff_eq] at term
      cases t with
      | mk txt pos =>
        change txt = _ ∨ txt = _ at term
        rcases term with rfl|rfl <;> constructor
    · contradiction
  · contradiction

-- Compare the raw parser tables, the actual resolved occurrences and the
-- complete decorated source file. Imports appended by the package printer
-- belong to the enclosing context, not to an initializer.
structure Evidence where
  packet : ParserReport
  resolver : Resolution
  file : Bytes
  deriving DecidableEq, Repr

def report (s : Scope) (fs : Factories) (c : Context) (suffix : Bytes) (p : Native) : Evidence :=
  let spans := arguments s fs p.item p.output.saves.length
  ⟨p.packet,p.resolver,decorate c p.obs spans p.item.tree.span p.output ++ suffix⟩

def replay (ops : Operators) (a : Accepts) (l : LayoutOf) (s : Scope) (st : Store)
    (other : Summaries) (raw : Bytes) (skip : Nat) (c : Context) (fs : Factories)
    (suffix : Bytes) (actual : Evidence) : Bool :=
  match lower ops a l s st other raw skip c with
  | none => false
  | some p => (reread p.output skip).isSome && decide (report s fs c suffix p = actual)

theorem agrees {ops a l s st other raw skip c fs suffix actual p}
    (made : lower ops a l s st other raw skip c = some p) :
    replay ops a l s st other raw skip c fs suffix actual = true ↔
    (∃ stream, reread p.output skip = some stream) ∧ report s fs c suffix p = actual := by
  simp [replay,made,Option.isSome_iff_exists]

theorem unique {ops a l s st other raw skip c fs suffix actual}
    (ok : replay ops a l s st other raw skip c fs suffix actual = true)
    {changed} (diff : changed ≠ actual) :
    replay ops a l s st other raw skip c fs suffix changed = false := by
  cases h : lower ops a l s st other raw skip c with
  | none => simp [replay,h] at ok
  | some p =>
    have found := ((agrees h).mp ok).2
    simp [replay,h,found,Ne.symm diff]

theorem sound {raw start before ts t tail it sep ops a l s st other c fs suffix actual}
    (src : Source raw start (before ++ (ts ++ t::tail))) (dec : Declaration {} ts it sep)
    (stop : Stop t)
    (ok : replay ops a l s st other raw before.length c fs suffix actual = true) :
    ∃ p dst xs u rest,
      lower ops a l s st other raw before.length c = some p ∧ p.item = it ∧
      Correct raw ts ops a l s st other c p ∧ report s fs c suffix p = actual ∧
      Preservation raw ts it p.output dst ((markers ts).map Prod.fst) ops a s p.obs ∧
      reread p.output before.length = some (xs,u,rest) ∧
      (∀ n flag, target xs u rest n flag = some (dst,u::rest)) := by
  by_cases good : ∃ o batch, Admitted ops a l s st other (parts it.tree)
      (ThorLocalAccess.frozen it) o batch
  · obtain ⟨o,batch,h⟩ := good
    obtain ⟨p,made,rfl,_,_,correct⟩ := produced src dec stop h c
    obtain ⟨⟨⟨xs,u,rest⟩,again⟩,same⟩ := (agrees made).mp ok
    obtain ⟨dst,preserved⟩ := correct.preserved
    exact ⟨p,dst,xs,u,rest,made,rfl,correct,same,preserved,again,
      parsedAgain preserved.printed again⟩
  · have no := invalid src dec stop (fun o b h => good ⟨o,b,h⟩) c
    simp [replay,no] at ok

-- No successful replay is required for the existence of the generated
-- plan. All three products are fixed by the source and the child contracts.
theorem plan {raw start before g rhs ty sep vs last t tail ops a l s st other o batch}
    (src : Source raw start (before ++ ((g.tokens ++ rhs) ++ t::tail)))
    (ord : Ordinary g.first) (h : Clause {} g rhs ty sep vs last) (stop : Stop t)
    (admitted : Admitted ops a l s st other (parts (record g ty sep vs last).tree)
      (ThorLocalAccess.frozen (record g ty sep vs last)) o batch)
    (c : Context) (fs : Factories) (suffix : Bytes) :
    let it := record g ty sep vs last
    ∃ p dst, lower ops a l s st other raw before.length c = some p ∧
      Preservation raw (g.tokens ++ rhs) it p.output dst (owners g) ops a s o ∧
      report s fs c suffix p = ⟨recorded (g.first.pos,last.span.2) g.first.pos sep
        (markers (g.tokens ++ rhs)) (emit it.tree c.base c.parent),resolved c.base s o,
        decorate c o (arguments s fs it (owners g).length) it.tree.span p.output ++ suffix⟩ := by
  obtain ⟨p,made,hit,obs,_,correct⟩ := produced src (.intro ord h) stop admitted c
  obtain ⟨dst,pr⟩ := correct.preserved
  rw [hit,obs,(events g rhs).1] at pr
  refine ⟨p,dst,made,pr,?_⟩
  simp only [report,correct.wire,correct.links,hit,obs,pr.printed.captures,parser h]

-- At the native interface the observed packet must be exactly the result
-- of the generated separator and owner policies. Recover it without using
-- the report as a premise about the names, types or edits.
theorem production {raw start before g rhs ty sep vs last t tail ops a l s st other c fs suffix actual}
    (src : Source raw start (before ++ ((g.tokens ++ rhs) ++ t::tail)))
    (ord : Ordinary g.first) (h : Clause {} g rhs ty sep vs last) (stop : Stop t)
    (ok : replay ops a l s st other raw before.length c fs suffix actual = true) :
    let it := record g ty sep vs last
    actual.packet = recorded (g.first.pos,last.span.2) g.first.pos sep
      (markers (g.tokens ++ rhs)) (emit it.tree c.base c.parent) ∧
    ∃ o batch out dst,
      Admitted ops a l s st other (parts it.tree) (ThorLocalAccess.frozen it) o batch ∧
      actual.resolver = resolved c.base s o ∧
      Preservation raw (g.tokens ++ rhs) it out dst (owners g) ops a s o ∧
      actual.file = decorate c o (arguments s fs it (owners g).length) it.tree.span out ++ suffix ∧
      (actions c.base (o.slots.map Prod.fst) out.defers).map Action.id = owners g := by
  obtain ⟨p,dst,_,_,_,_,hit,correct,rfl,pr,_,_⟩ := sound src (.intro ord h) stop ok
  have wire := correct.wire
  have admit := correct.admitted
  rw [hit] at wire admit
  rw [(events g rhs).1] at pr
  refine ⟨wire.trans (parser h _ _),p.obs,p.batch,p.output,dst,admit,correct.links,pr,?_,
    (deferred pr c.base).1⟩
  simp only [report,hit,pr.printed.captures]

end ThorLocalNative
