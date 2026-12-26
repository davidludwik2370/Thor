import ThorFrontClosure

/- Resolve in the same ordered image as the typed graph. A node key is a
   file ordinal and a preorder index. An answer includes the declaration
   AND its name slot, since one declaration can bind several names. -/
namespace ThorFrontProject
open ThorIndexFrontend ThorFrontFiles ThorFrontDiscovery ThorFrontCatalog
open ThorFrontResolve (Input Binding rows links candidates declarations)
open ThorFrontFrames (Table lexical upId)

abbrev Target := Nat × Nat × Nat
abbrev Answer := Option Target
abbrev Answers := List (Location × Answer)
abbrev Shape := String × List Nat × Edges Nat

structure Export where
  bytes : List Nat
  packet : ThorFrontParse.Packet
  shapes : List Shape
  deriving DecidableEq

structure Index where
  packet : ThorFrontParse.Packet
  wire : Wire
  table : Table
  edges : Links
  bindings : List Binding

abbrev Project := List (Option Index)

-- The file catalog records conditional top-level declarations. For local
-- declarations determine the path from enclosing When nodes, never from
-- the selected name or from a proposed answer.
def conditionAt (raw : List Nat) (w : Wire) (n : Nat) : Option Cond := do
  let r ← w[n]?
  let (lo,hi) ← r.wire.roles.lookup "cond"
  let ts ← ThorFrontLex.scan ((raw.drop lo).take (hi-lo)) lo
  let (test,tail) ← ThorFrontRead.condition ts
  guard (tail.isEmpty || (tail.length == 1 && ThorFrontParse.starts ";" tail))
  return test

def permitted (c : Catalog) (f : Nat) (w : Wire) (n j : Nat) : Bool := Id.run do
  if ThorFrontFrames.tag w j != "When" then return true
  let some h := c.hs[f]? | return false
  let some test := conditionAt h.source.raw w j | return false
  let some on := value c.flags test | return false
  let some r := w[j]? | return false
  let some body := r.wire.roles.lookup "body" | return false
  let site := ThorFrontResolve.interval w n
  return (decide (body.1 ≤ site.1 ∧ site.2 ≤ body.2)) == on

-- Keep disabled subtrees in preorder, but do not register any of their
-- bindings. Includes local declarations and fields inside an inactive proc.
def enabled (c : Catalog) (f : Nat) (w : Wire) (b : Binding) :=
  (b.decl :: ThorFrontResolve.ancestors w w.length b.decl).all fun j =>
    let site := (f,(ThorFrontResolve.interval w j).1)
    (c.ds.all fun d => d.site != site || active c.flags d.path) && permitted c f w b.decl j

def index (c : Catalog) (f : Nat) (p : ThorFrontParse.Packet) : Index :=
  let w := rows p.input
  let a := ThorFrontFrames.build w w.length
  let l := links p.input
  ⟨p,w,a,l,(ThorFrontResolve.bindings w a l p.input.promoted).filter (enabled c f w)⟩

def build (c : Catalog) (f : Nat) (h : Header) : Option (Option Index) := do
  if !h.active then return none
  let p ← ThorFrontParse.forFile h.source.name false h.source.raw
  guard (ThorFrontResolve.valid h.source.raw (rows p.input))
  return some (index c f p)

def collect (c : Catalog) : Option Project :=
  c.hs.zipIdx.mapM fun (h,f) => build c f h

def shape (i : Index) : List Shape :=
  i.wire.zipIdx.map fun (r,n) =>
    (r.kind,ThorFrontFrames.walk i.table i.wire.length (ThorFrontFrames.headAt i.table n),
     i.edges[n]?.getD ⟨[],[]⟩)

def exportOf (c : Catalog) (p : Project) :=
  p.zipIdx.map fun (x,f) => x.map fun (i : Index) =>
    Export.mk ((c.hs[f]?.map (fun (h : Header) => h.source.raw)).getD []) i.packet (shape i)

def fetch (p : Project) (f : Nat) := p[f]?.join

def sites (p : Project) : List Location :=
  p.zipIdx.flatMap fun (x,f) =>
    x.toList.flatMap fun i => i.wire.zipIdx.filterMap fun (r,n) =>
      if ["Ident","PolyType","Selector"].contains r.kind then some (f,n) else none

def order (s : List Location) :=
  s ++ s.reverse ++ s.zipIdx.filterMap fun (x,i) => if i % 2 == 0 then some x else none

def locals (i : Index) (n : Nat) :=
  candidates i.wire i.edges i.packet.input.mutableRows i.bindings n

def nearest (i : Index) (n : Nat) (name : String) :=
  ThorFrontFrames.query i.wire n (locals i n) name

-- Translate a byte-addressed package definition back to a declaration
-- slot. Never use the first row at a matching offset as a name.
def target (p : Project) (d : Raw) : Answer := do
  let i ← fetch p d.site.1
  let b ← i.bindings.find? fun b => b.frame == 0 && b.text == d.name &&
    (ThorFrontResolve.interval i.wire b.nameId).1 == d.site.2
  return (d.site.1,b.decl,b.nameId)

-- A declaration-only package still exports names. Its definitions are
-- deliberately absent from the executable specialization graph. Use the
-- same file and byte identities, without inventing runnable roots.
def surface (c : Catalog) := c.ds ++ c.hs.zipIdx.flatMap fun (h,f) =>
  if h.active && h.source.dir == "runtime/intrinsics" &&
     h.source.name == "intrinsics.thor" &&
     h.source.raw == ThorInput.word (include_str "../runtime/intrinsics/intrinsics.thor") then
    match collectRaw f h (h.body.length+1) [] h.body with
    | some (ds,[]) => ds
    | _ => []
  else []

def globalName (c : Catalog) (p : Project) (f : Nat) (dir name : String) (qualified : Bool) :=
  (lookup c.flags ⟨f,dir,name,qualified⟩ (surface c)).bind (target p)

def base (c : Catalog) (p : Project) (f : Nat) (i : Index) (n : Nat) (name : String) :
    Answer := do
  if let some b := nearest i n name then return (f,b.declaration,b.slot)
  let h ← c.hs[f]?
  globalName c p f h.source.dir name false

def resolve (c : Catalog) (p : Project) (site : Location) : Answer := do
  let (f,n) := site
  let i ← fetch p f
  let r ← i.wire[n]?
  let h ← c.hs[f]?
  if r.kind == "Selector" then
    let a ← ThorFrontResolve.edge i.edges n "expr"
    let obj ← i.wire[a]?
    guard (obj.kind == "Ident" && (base c p f i a obj.name).isNone)
    let field ← i.wire[← ThorFrontResolve.edge i.edges n "field"]?
    let e ← h.imports.find? (fun e => e.alias == obj.name && e.alias != "_")
    return ← globalName c p f e.dir field.name true
  guard ((r.kind == "Ident" || r.kind == "PolyType") && r.name != "_" && !r.name.isEmpty)
  if let some b := base c p f i n r.name then return b
  h.imports.findSome? fun e =>
    if e.opened || e.picks.contains r.name then globalName c p f e.dir r.name true else none

def answers (c : Catalog) (p : Project) (ks : List Location) : Answers :=
  ks.map fun k => (k,resolve c p k)

def replay (c : Catalog) (p : Project) := answers c p (order (sites p))

-- Translate successful node queries to the exact byte locations consumed
-- by the typed projection, preserving multiple slots and file identities.
def address (p : Project) (t : Target) : Option Location := do
  let i ← fetch p t.1
  let name ← i.wire[t.2.2]?
  return (t.1,name.span.1)

def reference (p : Project) (f : Nat) (i : Index) (body : Nat) (rs : Answers)
    (n : Nat) : Option (Nat × Location) := do
  let r ← i.wire[n]?
  guard (r.kind == "Ident" && descends i.wire body i.wire.length n)
  let parent := upId i.wire n
  guard (! (["Selector","FieldValue"].contains (ThorFrontFrames.tag i.wire parent) &&
      ThorFrontResolve.edge i.edges parent "field" == some n))
  let some hit ← rs.lookup (f,n) | none
  let addr ← address p hit
  return (r.span.1,addr)

def bodyLinks (p : Project) (rs : Answers) (proc : Location) : Option (List (Nat × Location)) := do
  let i ← fetch p proc.1
  let ids := List.range i.wire.length
  let [n] := ids.filter (fun j => ThorFrontFrames.tag i.wire j == "Procedure" &&
    (ThorFrontResolve.interval i.wire j).1 == proc.2) | none
  let b ← ThorFrontResolve.edge i.edges n "body"
  let sig ← ThorFrontResolve.edge i.edges n "type"
  let defaults := ids.filterMap fun j => do
    guard (ThorFrontFrames.tag i.wire j == "Procedure" && descends i.wire sig i.wire.length j)
    ThorFrontResolve.edge i.edges j "body"
  return (defaults ++ [b]).flatMap fun block => ids.filterMap (reference p proc.1 i block rs)

theorem activeBinding {c f packet b} (stored : b ∈ (index c f packet).bindings)
    {j} (parent : j ∈ b.decl :: ThorFrontResolve.ancestors (rows packet.input)
       (rows packet.input).length b.decl)
    {d} (top : d ∈ c.ds)
    (same : d.site = (f,(ThorFrontResolve.interval (rows packet.input) j).1)) :
    active c.flags d.path = true := by
  have h := List.all_eq_true.mp (List.mem_filter.mp stored).2 j parent
  simp only [Bool.and_eq_true] at h
  simpa [same] using List.all_eq_true.mp h.1 d top

theorem branchBinding {c f packet b} (stored : b ∈ (index c f packet).bindings)
    {j} (parent : j ∈ b.decl :: ThorFrontResolve.ancestors (rows packet.input)
       (rows packet.input).length b.decl) :
    permitted c f (rows packet.input) b.decl j = true := by
  have h := List.all_eq_true.mp (List.mem_filter.mp stored).2 j parent
  simp only [Bool.and_eq_true] at h
  exact h.2

theorem nearestBinding {i : Index} {n} (ordered : ThorFrontRoles.Ordered i.wire)
    (within : n < i.wire.length) (name) (x : ThorFrontLookup.Candidate) :
    nearest i n name = some x ↔ ThorFrontLookup.Admits name x ∧ ∃ before after,
      ((lexical i.wire i.wire.length n).map (locals i n)).flatten = before ++ x :: after ∧
      ∀ y ∈ before, ¬ThorFrontLookup.Admits name y :=
  ThorFrontFrames.nearest ordered within _ _ _

theorem noFallback {c p f i n name b} (chosen : nearest i n name = some b) :
    base c p f i n name = some (f,b.declaration,b.slot) := by
  simp [base,chosen]

theorem packageBinding {c p f dir name q t}
    (resolved : globalName c p f dir name q = some t) :
    ∃ d, lookup c.flags ⟨f,dir,name,q⟩ (surface c) = some d ∧ target p d = some t ∧
      d.pkg = dir ∧ d.name = name ∧ active c.flags d.path = true ∧
      (d.localOnly = true → q = false ∧ d.site.1 = f) := by
  obtain ⟨d,a,b⟩ := Option.bind_eq_some_iff.mp resolved
  exact ⟨d,a,b,visible a⟩

theorem traced {c p k v} (hit : (k,v) ∈ replay c p) : resolve c p k = v := by
  obtain ⟨x,_,eq⟩ := List.mem_map.mp hit
  cases eq
  rfl

theorem covers {c p k} (site : k ∈ sites p) : (k,resolve c p k) ∈ replay c p := by
  exact List.mem_map.mpr ⟨k,List.mem_append_left _ (List.mem_append_left _ site),rfl⟩

-- Coverage follows from membership of the original wire, rather than
-- assuming the emitter reported every use. Include unsuccessful lookups.
theorem siteOfRow {p f i n r} (file : fetch p f = some i) (row : i.wire[n]? = some r)
    (name : r.kind ∈ ["Ident","PolyType","Selector"]) :
    (f,n) ∈ sites p := by
  obtain ⟨entry,pos,eq⟩ := Option.bind_eq_some_iff.mp file
  change entry = some i at eq
  subst entry
  have fp : p.zipIdx[f]? = some (some i,f) := by simp [List.getElem?_zipIdx,pos]
  have np : i.wire.zipIdx[n]? = some (r,n) := by simp [List.getElem?_zipIdx,row]
  refine List.mem_flatMap.mpr ⟨_,List.mem_of_getElem? fp,?_⟩
  refine List.mem_flatMap.mpr ⟨i,by simp,?_⟩
  refine List.mem_filterMap.mpr ⟨_,List.mem_of_getElem? np,?_⟩
  simp [name]

theorem answered {c p k} (site : k ∈ sites p) :
    (replay c p).lookup k = some (resolve c p k) := by
  cases e : (replay c p).lookup k with
  | none =>
    have ne := List.lookup_eq_none_iff.mp e _ (covers (c := c) site)
    simp at ne
  | some v =>
    obtain ⟨a,b,eq,_⟩ := List.lookup_eq_some_iff.mp e
    have member : (k,v) ∈ replay c p := by rw [eq]; simp
    exact congrArg some (traced member).symm


theorem entry {c p f h} (ok : collect c = some p) (position : c.hs[f]? = some h) :
    ∃ v, build c f h = some v ∧ p[f]? = some v := by
  have pos : c.hs.zipIdx[f]? = some (h,f) := by simp [List.getElem?_zipIdx,position]
  unfold collect at ok
  generalize hz : c.hs.zipIdx = xs at ok pos
  clear hz position
  generalize f = j at pos ⊢
  -- Keep the file id in the pair fixed as the list index decreases.
  suffices aux : ∀ u, xs[u]? = some (h,j) → ∃ v, build c j h = some v ∧ p[u]? = some v from aux j pos
  clear pos
  induction xs generalizing p with
  | nil => simp
  | cons x xs ih =>
    intro u atPos
    rw [List.mapM_cons] at ok
    obtain ⟨a,ha,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨ys,hy,ret⟩ := Option.bind_eq_some_iff.mp rest
    cases ret
    cases u with
    | zero => simp at atPos; subst x; exact ⟨a,ha,rfl⟩
    | succ u => exact ih hy u atPos

theorem activeFile {c p f h} (ok : collect c = some p) (position : c.hs[f]? = some h)
    (on : h.active = true) :
    ∃ packet, ThorFrontParse.forFile h.source.name false h.source.raw = some packet ∧
      ThorFrontResolve.valid h.source.raw (rows packet.input) = true ∧
      fetch p f = some (index c f packet) ∧
      (exportOf c p)[f]? = some (some ⟨h.source.raw,packet,shape (index c f packet)⟩) := by
  obtain ⟨v,ok',eq⟩ := entry ok position
  simp [build,on,guard,Option.bind_eq_some_iff] at ok'
  obtain ⟨t,parsed,valid,rfl⟩ := ok'
  refine ⟨t,parsed,valid,by simp [fetch,eq],?_⟩
  simp [exportOf,List.getElem?_zipIdx,eq,position]
  rfl

end ThorFrontProject
