import ThorParsedTypes

/- Match both qualified and unqualified calls, including indirect
   calls, against their callee node. An unqualified-use comparison alone
   misses a package selector whose receiver has a different binding. -/
namespace ThorParsedTargets
open ThorParsedGraph (construct Entry)
open ThorFrontProject (fetch Index resolve address)
open ThorFrontFiles (Location)
open ThorFrontCatalog (Catalog)
open ThorSemanticScope (Files)
open ThorParsedProgram (decode atSite)
set_option maxRecDepth 10000
set_option maxHeartbeats 2800000

abbrev Edge := Location × Location
def edges (e : Entry) : List Edge :=
  e.2.1.uses.map (fun u => (u.call.pos,u.target)) ++
    e.2.1.via.map (fun v => (v.observed.callSite,v.symbol))

def callees (idx : Index) (atByte : Nat) :=
  (List.range idx.wire.length).filterMap fun i => do
    let r ← idx.wire[i]?
    guard (r.kind == "Call" && r.span.1 == atByte)
    let j ← ThorFrontResolve.edge idx.edges i "callee"
    let callee ← idx.wire[j]?
    guard (callee.parent == some i && callee.span.1 == atByte)
    return (i,j)

def live (c : Catalog) (f i : Nat) : Bool :=
  match (ThorOccurrenceProject.project c)[f]? with
  | some (_,_,.parsed a) => a.nodes[i]?.any (·.state == .enabled)
  | _ => false

theorem enabled {c f i h a n}
    (pos : c.hs[f]? = some h)
    (slot : (ThorOccurrenceProject.project c)[f]? = some (f,h.source,.parsed a))
    (form : (decode (atSite a i)).info = some n)
    (hi : i < (ThorFrontResolve.rows a.packet.1.input).length) :
    live c f i ↔ n.state = .enabled := by
  rw [atSite,ThorParsedProgram.recovers] at form
  have same := (ThorParsedTree.tracked (ThorParsedTree.parsed pos slot hi)).2.1.symm.trans form
  simp [live,slot,same]

def target (c : Catalog) (fs : Files) (loc : Location) : Option Location := do
  let p := ThorSemanticScope.project fs
  let idx ← fetch p loc.1
  let [(i,j)] := callees idx loc.2 | none
  let t ← resolve c p (loc.1,j)
  guard (live c loc.1 i && live c loc.1 j && live c t.1 t.2.1 && live c t.1 t.2.2)
  address p t

def check (c fs) (e : Entry) :=
  (edges e).all fun edge =>
    edge.1.1 == e.1.proc.1 && target c fs edge.1 == some edge.2

def derive (img root flags fuel limit) := do
  let (w,fs,es) ← construct img root flags fuel limit
  guard (es.all (check w.catalog fs))
  return (w,fs,es)

theorem derived {img root flags fuel limit w fs es} :
    derive img root flags fuel limit = some (w,fs,es) ↔
      construct img root flags fuel limit = some (w,fs,es) ∧
      ∀ e ∈ es, ∀ edge ∈ edges e,
        edge.1.1 = e.1.proc.1 ∧ target w.catalog fs edge.1 = some edge.2 := by
  have h (a : Entry) : check w.catalog fs a ↔ ∀ edge ∈ edges a,
        edge.1.1 = a.1.proc.1 ∧ target w.catalog fs edge.1 = some edge.2 := by simp [check]
  constructor
  · intro ok
    simp [derive,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,run,all,rfl,rfl,rfl⟩ := ok
    exact ⟨run,fun a hit => (h a).mp (by obtain ⟨_,_,_⟩ := a; exact all _ _ _ hit)⟩
  · rintro ⟨run,all⟩
    have good : es.all (check w.catalog fs) = true :=
      List.all_eq_true.mpr fun e m => (h e).mpr (all e m)
    simp [derive,run,good,guard]

theorem origin {c fs loc dest} (loaded : ThorParsedIndex.files c = some fs)
    (ok : target c fs loc = some dest) :
    ∃ h a i j n m t,
      (ThorOccurrenceProject.project c)[loc.1]? = some (loc.1,h,.parsed a) ∧
      (decode (atSite a i)).info = some n ∧ n.row.kind = "Call" ∧ n.row.span.1 = loc.2 ∧
      (decode (atSite a j)).info = some m ∧ m.row.parent = some i ∧ m.row.span.1 = loc.2 ∧
      n.state = .enabled ∧ m.state = .enabled ∧ live c t.1 t.2.1 ∧ live c t.1 t.2.2 ∧
      resolve c (ThorSemanticScope.project fs) (loc.1,j) = some t ∧
      ThorFrontOrigin.Registered (ThorSemanticScope.project fs) t ∧
      address (ThorSemanticScope.project fs) t = some dest := by
  simp only [target,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨idx,hit,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i i j single
  obtain ⟨t,found,addr⟩ := Option.bind_eq_some_iff.mp ok
  simp [guard,Option.bind_eq_some_iff] at addr
  obtain ⟨⟨on,callee,decl,slot⟩,addr⟩ := addr
  have member : (i,j) ∈ callees idx loc.2 := by simp [single]
  obtain ⟨p,_,good⟩ := List.mem_filterMap.mp member
  simp [guard,Option.bind_eq_some_iff] at good
  obtain ⟨r,row,⟨kind,off⟩,q,_,s,child,⟨par,start⟩,rfl,rfl⟩ := good
  obtain ⟨h,a,pos,fromFile,rfl⟩ := ThorParsedIndex.origin loaded hit
  obtain ⟨n,here,_,eq,_⟩ := ThorParsedIndex.shape pos fromFile row
  obtain ⟨m,there,_,same,_⟩ := ThorParsedIndex.shape pos fromFile child
  exact ⟨_,a,_,_,n,m,t,fromFile,here,by rw [eq,kind],by rw [eq,off],
    there,by rw [same,par],by rw [same,start],
    (enabled pos fromFile here (List.getElem?_eq_some_iff.mp row).choose).mp on,
    (enabled pos fromFile there (List.getElem?_eq_some_iff.mp child).choose).mp callee,
    decl,slot,found,ThorFrontOrigin.resolvedSlot found,addr⟩

def report (img root flags fuel limit) :=
  (derive img root flags fuel limit).map fun (w,fs,es) =>
    ThorFrontCanonical.canonical w (ThorParsedGraph.nodes es) (ThorSemanticScope.project fs)

end ThorParsedTargets
