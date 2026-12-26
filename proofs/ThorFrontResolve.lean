import ThorFrontOverlay

/- Single active file, ordinary identifiers. The packet is projected from
   the parser, never populated with answers from the resolver. This relation
   checks an observation against that packet. It does not certify that the
   packet is the unique parse. Package fallback, chained and package-wide promotions,
   conditional registration and implicit binders are outside this projection. -/
namespace ThorFrontResolve
open ThorFrontFrames ThorFrontRoles ThorFrontLookup ThorIndexFrontend ThorIndexRoute ThorInput

structure Input where
  raw : Wire
  features : List ThorFrontOverlay.Feature
  mutableRows : List Nat
  parts : List (Span × List (String × Span))
  promoted : List Nat

def rows (p : Input) := ThorFrontOverlay.applyAll p.raw p.features

-- Production offsets count UTF-8 bytes, including non-ASCII identifiers.
def spelling (s : String) : Bytes := s.toUTF8.data.toList.map UInt8.toNat

-- A generated identifier has no source spelling. Restrict the exception
-- to its own wrapper kind and to the exact zero-width callee child.
def wrappers : List (String × String) := [
  ("Run","__thor_run"),("Runtime","__thor_runtime"),("Interpolation","__thor_interpolation"),
  ("SwitchExpr","__thor_switch_expression"),("CompileSwitchExpr","__thor_switch_expression"),
  ("SwitchResults","__thor_switch_results"),("SwitchBreak","__thor_switch_break"),
  ("Comprehension","__thor_comprehension"),("SetType","__thor_set_type"),
  ("FallbackList","__thor_fallback_list")]

def synthetic (w : Wire) (i : Nat) (r : Row) : Bool :=
  if r.name == "_" then
    -- An unnamed input/result occupies a synthetic placeholder before
    -- its type. Require the actual name role, parent and type start.
    r.span.2 == r.span.1 && r.parent.any fun j => w[j]?.any fun f =>
      f.kind == "Field" && f.span.1 == r.span.1 &&
      f.wire.groups.lookup "names" == some [r.span] &&
      (f.wire.roles.lookup "type").any (fun s => s.1 == r.span.1) &&
      resolveSpan w j r.span == some i
  else r.span.1 == r.span.2 &&
    r.parent.any fun j => w[j]?.any fun a =>
      (wrappers.lookup a.kind == some r.name ||
       (a.kind == "Comprehension" && r.name == "__thor_comprehension_unpack")) &&
      a.span.1 == r.span.1 &&
      a.wire.roles.lookup "callee" == some r.span && resolveSpan w j r.span == some i

def valid (src : Bytes) (w : Wire) :=
  !w.isEmpty && (List.range w.length).all fun i =>
    w[i]?.any fun r =>
      ThorFrontSyntax.grammar.contains r.kind && r.span.1 ≤ r.span.2 && r.span.2 ≤ src.length &&
      (r.kind != "Ident" || synthetic w i r || field src r.span == spelling r.name) &&
      (match r.parent with
       | none => i == 0 && r.kind == "File"
       | some parent => parent < i)

theorem validRow {src w} (ok : valid src w = true) {i : Nat} {r : Row} (atRow : w[i]? = some r) :
    (r.kind = "Ident" → synthetic w i r = false → field src r.span = spelling r.name) ∧
    (∀ p, r.parent = some p → p < i) := by
  have hi := (List.getElem?_eq_some_iff.mp atRow).choose
  unfold valid at ok
  rw [Bool.and_eq_true] at ok
  have checked := List.all_eq_true.mp ok.2 i (List.mem_range.mpr hi)
  simp only [atRow, Option.any_some, Bool.and_eq_true] at checked
  constructor
  · intro kind real
    simpa [kind,real] using checked.1.2
  · intro p hp
    simpa [hp] using checked.2

theorem classified {src w} (ok : valid src w = true) {i : Nat} {r : Row} (atRow : w[i]? = some r) :
    r.kind ∈ ThorFrontSyntax.ordinary ∨ r.kind = "Block" ∨ r.kind = "Case" ∨
    r.kind ∈ ThorFrontSyntax.passive := by
  have hi := (List.getElem?_eq_some_iff.mp atRow).choose
  rw [valid,Bool.and_eq_true] at ok
  have check := List.all_eq_true.mp ok.2 i (List.mem_range.mpr hi)
  simp only [atRow,Option.any_some,Bool.and_eq_true] at check
  simpa [ThorFrontSyntax.grammar, or_assoc] using check.1.1.1.1

theorem ordered {src w} (ok : valid src w = true) : Ordered w := by
  intro i p hp
  obtain ⟨r,hr,par⟩ := Option.bind_eq_some_iff.mp hp
  exact (validRow ok hr).2 p par

def ids (l : Links) (i : Nat) :=
  (l[i]?.bind fun e => e.groups.lookup "names").getD []

def edge (l : Links) (i : Nat) (k : String) := l[i]?.bind fun e => e.roles.lookup k

def ancestors (w : Wire) : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,i => match w[i]?.bind Row.parent with
    | none => []
    | some p => p :: ancestors w n p

def prototype (w : Wire) (i : Nat) (fields : Bool) :=
  (ancestors w w.length i).find? fun j =>
    ["ProcedureType","StructType","UnionType"].contains (tag w j) ||
    (fields && tag w j == "BitFieldType")

def home (w : Wire) (sig : Nat) :=
  let p := upId w sig
  if tag w p == "Procedure" then p else sig

def owner (w : Wire) (a : Table) (l : Links) (i : Nat) : Option Nat := do
  match tag w i with
  | "Declaration" => return outerAt a i
  | "Range" | "TypeSwitch" => return i
  | "Field" =>
    let sig ← prototype w i true
    if tag w sig == "ProcedureType" then return home w sig
    guard (edge l sig "params" == some (upId w i))
    return sig
  | "PolyType" =>
    return ((prototype w i false).map (home w)).getD (outerAt a i)
  | _ => none

theorem aggregateField {w a l i sig} (fieldTag : tag w i = "Field")
    (h : prototype w i true = some sig) (agg : tag w sig ≠ "ProcedureType") :
    owner w a l i = some sig ↔ edge l sig "params" = some (upId w i) := by
  by_cases eq : edge l sig "params" = some (upId w i) <;> simp [owner,fieldTag,h,agg,eq,guard,failure]

theorem polyOwner {w a l i sig} (poly : tag w i = "PolyType")
    (h : prototype w i false = some sig) (agg : tag w (upId w sig) ≠ "Procedure") :
    owner w a l i = some sig := by simp [owner,poly,h,home,agg]

def binderName (w : Wire) (l : Links) (j : Nat) : Option String := do
  let r ← w[j]?
  if r.kind == "Unary" && r.op == "&" then
    let n ← edge l j "expr"
    let x ← w[n]?
    guard (x.kind == "Ident")
    return x.name
  guard (r.kind == "Ident" || r.kind == "PolyType")
  return r.name

structure Binding where
  frame : Nat
  decl : Nat
  nameId : Nat
  text : String

def declarations (w : Wire) (a : Table) (l : Links) : List Binding :=
  (List.range w.length).flatMap fun i =>
    match owner w a l i with
    | none => []
    | some frame =>
      let names := if tag w i == "PolyType" then [i] else ids l i
      names.filterMap fun j => do
        let name ← binderName w l j
        guard (!name.isEmpty && name != "_")
        return ⟨frame,i,j,name⟩

-- A using parameter introduces aliases for the immediate fields of its
-- record. Keep the original parameter slot as the owner. Ordinary bindings
-- come first within the same scope. Ambiguous record types supply no aliases.
def promotedFields (w : Wire) (l : Links) (ds : List Binding) (b : Binding) :
    List Binding := Id.run do
  if tag w b.decl != "Field" || tag w b.frame != "Procedure" then return []
  let some ty := edge l b.decl "type" | return []
  let ty := if tag w ty == "PointerType" then (edge l ty "elem").getD ty else ty
  let some name := binderName w l ty | return []
  -- An unrelated procedure's local cannot hide a package type.
  let scopes := ThorFrontFrames.lexical w w.length ty
  let [recName] := ds.filter (fun x => x.text == name && scopes.contains x.frame) | return []
  if recName.frame != 0 then return []
  let some [record] := l[recName.decl]?.bind (fun e => e.groups.lookup "values") | return []
  if tag w record != "StructType" then return []
  let some fields := edge l record "fields" | return []
  return (List.range w.length).flatMap fun i =>
    if upId w i != fields || tag w i != "Field" then [] else
    (ids l i).filterMap fun slot => do
      let member ← binderName w l slot
      guard (!member.isEmpty && member != "_")
      return {b with text := member}

def bindings (w : Wire) (a : Table) (l : Links) (promoted : List Nat) :=
  let ds := declarations w a l
  if promoted.isEmpty then ds else
    ds ++ ds.flatMap fun b => if promoted.contains b.decl then promotedFields w l ds b else []

theorem directFirst (w a l promoted) :
    ∃ aliases, bindings w a l promoted = declarations w a l ++ aliases := by
  simp only [bindings]
  split
  · exact ⟨[],by simp⟩
  · exact ⟨_,rfl⟩

def interval (w : Wire) (i : Nat) := (w[i]?.map Row.span).getD (0,0)

def firstChild (w : Wire) (i : Nat) (accept : Nat → Bool) :=
  (List.range w.length).find? fun j => accept j && descends w i w.length j

theorem selected {w i accept j} (order : Ordered w) (h : firstChild w i accept = some j) :
    Below w i j ∧ accept j = true ∧
    ∀ k, k < j → Below w i k → accept k = false := by
  have hj := List.mem_range.mp (List.mem_of_find?_eq_some h)
  obtain ⟨check,pre,post,eq,earlier⟩ := List.find?_eq_some_iff_append.mp h
  simp only [Bool.and_eq_true] at check
  refine ⟨sound check.2,check.1,?_⟩
  intro k hk child
  have before : k ∈ pre := by
    have sorted := List.pairwise_lt_range (n := w.length)
    rw [eq, List.pairwise_append] at sorted
    have mem := List.mem_range.mpr (Nat.lt_trans hk hj)
    rw [eq, List.mem_append, List.mem_cons] at mem
    rcases mem with yes|same|later
    · exact yes
    · omega
    · have rev := (List.pairwise_cons.mp sorted.2.1).1 k later
      omega
  have hit := complete order child (Nat.lt_trans hk hj)
  simpa [hit] using earlier k before

def memberAt (w : Wire) (i : Nat) (s : Span) :=
  firstChild w i fun j => interval w j == s &&
    !["Return","Block","If","Range","ComprehensionBody","ProcedureType","Fields"].contains (tag w j)

-- The native map has sorted keys. A structural insertion sort on these
-- small role lists also reduces inside the kernel for concrete packets.
def insertRole (x : String × Nat) : List (String × Nat) → List (String × Nat)
  | [] => [x]
  | y::ys => if x.1 ≤ y.1 then x::y::ys else y::insertRole x ys

-- The original packet contains spans, including several wrappers sharing
-- the range's span. No role id is supplied here. Use the normalized range
-- expression and choose the first non-wrapper descendant for each part.
def derive (w : Wire) (l : Links) (parts : List (Span × List (String × Span)))
    (i : Nat) (e : Edges Nat) : Edges Nat := Id.run do
  let mut roles := e.roles
  if tag w i == "Comprehension" then
    if let some loopId := firstChild w i fun j => tag w j == "Range" then
      roles := ("loop",loopId)::roles
      if let some j := edge l loopId "expr" then roles := ("expr",j)::roles
      for (k,s) in (parts.lookup (interval w i)).getD [] do
        if ["type","output","key","cond"].contains k then
          if let some j := memberAt w i s then roles := (k,j)::roles
  return {e with roles := roles.foldr insertRole []}

-- Share the enumeration across span queries. Constructing the same
-- (row, index) list for every edge dominates large source replays.
def enumerate (w : Wire) :=
  let indexed := w.zipIdx
  let atSpan := fun (i : Nat) (s : Span) =>
    let ids := indexed.filterMap fun (n,j) =>
      if n.span == s && j != i then some j else none
    prefer (descends w i w.length) ids
  indexed.map fun (row,i) => resolveEdges (atSpan i) row.wire

theorem enumerate_eq (w : Wire) : enumerate w = normalize w := rfl

def links (p : Input) :=
  let w := rows p
  let l := enumerate w
  l.zipIdx.map fun (e,i) => derive w l p.parts i e


def binderHeader (w : Wire) (l : Links) (i d : Nat) (parents : List Nat) :=
  let inside := fun j => j == i || parents.contains j
  let atName := (ids l d).any inside
  match tag w d with
  | "Range" => ThorFrontSyntax.header atName ((edge l d "body").any inside)
  | "TypeSwitch" =>
    let inArm := parents.any fun j =>
      tag w j == "Case" && upId w (upId w j) == d &&
      (w[j]?.bind fun r => r.wire.roles.lookup "colon").any fun (span : Span) =>
        (interval w i).1 ≥ span.2
    ThorFrontSyntax.header atName inArm
  | _ => false

def candidates (w : Wire) (l : Links) (ms : List Nat) (ds : List Binding) (i : Nat)
    (frame : Nat) : Frame :=
  let parents := ancestors w w.length i
  let site := interval w i
  let localVar := fun j => tag w j == "Declaration" && ms.contains j
  let own := parents.find? fun j => localVar j && !(ids l j).contains i
  let param := parents.find? fun j =>
    tag w j == "Field" && ["type","default"].any fun k =>
      (edge l j k).any fun child =>
        let part := interval w child
        part.1 ≤ site.1 && site.2 ≤ part.2
  ds.filterMap fun b => do
    guard (frame == b.frame)
    let later := decide (site.1 ≥ (interval w b.decl).2)
    let facts : ThorFrontPolicy.Facts := fun
      | .binderHeader => binderHeader w l i b.decl parents
      | .initializer => own == some b.decl
      | .fileScope => frame == 0
      | .ordered => localVar b.decl
      | .after => later
      | .declarationName => localVar b.decl && !later && (ids l b.decl).contains i
      | .fieldInput => param.any fun j => (ids l j).contains b.nameId
    return ⟨b.text,0,b.decl,b.nameId,facts,true⟩

def buckets (p : Input) (i : Nat) :=
  let w := rows p
  let l := links p
  candidates w l p.mutableRows (bindings w (build w w.length) l p.promoted) i

theorem firstBinding {src} {p : Input} (ok : valid src (rows p) = true)
    {i : Nat} (site : i < p.raw.length) (name : String) (c : Candidate) :
    let w := rows p
    query w i (buckets p i) name = some c ↔ Admits name c ∧ ∃ before after,
      ((lexical w w.length i).map (buckets p i)).flatten = before ++ c :: after ∧
      ∀ d ∈ before, ¬Admits name d :=
  by
    have eq := congrArg List.length (ThorFrontOverlay.stable p.raw p.features)
    simp only [List.length_map] at eq
    exact nearest (ordered ok) (by unfold rows; rw [eq]; exact site) (buckets p i) name c

abbrev Observation := String × List Nat × Option (Nat × Nat) × Edges Nat

-- Preserve declaration order, shadowing and all negative lookups while
-- constructing visibility predicates only for bindings with the right name.
def matching (ds : List Binding) (name : String) := ds.filter (·.text == name)

theorem matchingFrame (w l ms i f name) (ds : List Binding) :
    (candidates w l ms (matching ds name) i f).filter (·.spelling == name) =
      (candidates w l ms ds i f).filter (·.spelling == name) := by
  induction ds with
  | nil => rfl
  | cons b ds ih =>
    unfold matching candidates at *
    by_cases text : b.text = name <;> by_cases frame : f = b.frame <;>
      simp [text,frame,guard] at ih ⊢ <;> exact ih

theorem matchingSearch (w l ms ds i name) (fs : List Nat) :
    search name (fs.map (candidates w l ms (matching ds name) i)) =
      search name (fs.map (candidates w l ms ds i)) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp only [List.map_cons, search, matchingFrame, ih]

def observations (p : Input) (w : Wire) (a : Table) (l : Links) (ds : List Binding) :
    List Observation :=
  w.zipIdx.map fun (r,i) =>
    let frames := walk a w.length (headAt a i)
    let target := if r.kind == "Ident" && r.span.1 < r.span.2 then
        (search r.name (frames.map (candidates w l p.mutableRows (matching ds r.name) i))).map fun c =>
          (c.declaration,c.slot)
      else none
    (r.kind,frames,target,l[i]?.getD ⟨[],[]⟩)

def observe (p : Input) : List Observation :=
  let w := rows p
  let a := build w w.length
  let l := links p
  let ds := bindings w a l p.promoted
  observations p w a l ds

def accepts (src : Bytes) (p : Input) (out : List Observation) :=
  valid src (rows p) && decide (observe p = out)

theorem exact {src p out} : accepts src p out = true ↔ valid src (rows p) = true ∧ observe p = out := by
  simp [accepts]

theorem different {src p out} (ok : accepts src p out = true) {bad : List Observation}
    (diff : bad ≠ out) : accepts src p bad = false := by
  simp [accepts, (exact.mp ok).2, Ne.symm diff]


-- At every row of a successful replay, including misses, all observed links
-- and lexical frames are determined by the original packet.
theorem observed {src p out} (ok : accepts src p out = true) {i : Nat} {r : Row}
    (row : (rows p)[i]? = some r) :
    let w := rows p
    let found := if r.kind == "Ident" && r.span.1 < r.span.2 then
        (search r.name ((lexical w w.length i).map (buckets p i))).map fun c =>
          (c.declaration,c.slot)
      else none
    out[i]? = some (r.kind,lexical w w.length i,found,(links p)[i]?.getD ⟨[],[]⟩) := by
  obtain ⟨v,rfl⟩ := exact.mp ok
  have order : Ordered (rows p) := ordered v
  have site := (List.getElem?_eq_some_iff.mp row).choose
  simp only [observe, observations, List.getElem?_map, List.getElem?_zipIdx, row, Option.map_some,
    Nat.zero_add, matchingSearch, compressed order site site site]
  rfl

end ThorFrontResolve
