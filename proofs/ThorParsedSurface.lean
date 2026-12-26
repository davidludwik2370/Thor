import ThorParsedChecks

/- Attribute-bearing procedures and runtime globals still contribute
   package names before executable signatures have been constructed.
   Recover those names from enabled outermost packet bindings. These
   fallback entries are lookup-only. They never create executable roots. -/
namespace ThorParsedSurface
open ThorFrontCatalog (Catalog Raw)
open ThorFrontDiscovery (Header)
open ThorFrontResolve (Binding edge interval)
open ThorSemanticSites (File group name kind)
open ThorFrontFiles (Flags)
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

def attributes (u : File) (d : Nat) :=
  ((group u d "attributes").getD []).flatMap fun a => (group u a "elems").getD []

def policy (u : File) (h : Header) (d : Nat) : Option Bool := do
  let elems := attributes u d
  let tags ← elems.mapM fun i => do
    if kind u i == "Ident" then return name u i
    return name u (← edge u.l i "field")
  guard (tags.all (fun x => ["contract","unused","export"].contains x))
  return h.localOnly

def outer (u : File) (b : Binding) :=
  b.frame == 0 && kind u b.decl == "Declaration" && b.text != "_" &&
  (ThorFrontResolve.ids u.l b.decl).contains b.nameId

def exported (f : Nat) (h : Header) (u : File) (b : Binding) : Option Raw := do
  let priv ← policy u h b.decl
  return ⟨(f,(interval u.w b.nameId).1),h.source.dir,b.text,priv,[],[]⟩

def packet (c : Catalog) (f : Nat) (h : Header) : Option (List Raw) := do
  if !h.active then return []
  guard (h.source.dir != "runtime/intrinsics" &&
    decide ((h.imports.filter (·.alias != "_")).map ThorFrontDiscovery.Edge.alias).Nodup)
  let .parsed a := ThorOccurrenceProject.read f c.flags h | none
  let u := ThorParsedChecks.view c [] f a
  let idx := ThorFrontProject.index c f a.packet.1
  (idx.bindings.filter (outer u)).mapM (exported f h u)

theorem provenance {c f h ds r} (active : h.active = true)
    (done : packet c f h = some ds) (mem : r ∈ ds) :
    ∃ a b, ThorOccurrenceProject.read f c.flags h = .parsed a ∧
      b ∈ (ThorFrontProject.index c f a.packet.1).bindings ∧
      let u := ThorParsedChecks.view c [] f a
      outer u b ∧ policy u h b.decl = some r.localOnly ∧ r.name = b.text ∧
      r.site = (f,(interval u.w b.nameId).1) ∧ r.pkg = h.source.dir ∧ r.payload = [] := by
  simp only [packet,active,Bool.not_true,Bool.false_eq_true,↓reduceIte,Bind.bind,
    Option.bind_eq_some_iff] at done
  obtain ⟨_,_,yes⟩ := done
  split at yes <;> try contradiction
  rename_i a read
  obtain ⟨b,hit,built⟩ := (ThorFrontPackage.image yes _).mp mem
  obtain ⟨pos,out⟩ := List.mem_filter.mp hit
  obtain ⟨priv,vis,eq⟩ := Option.bind_eq_some_iff.mp built
  cases eq
  exact ⟨a,b,read,pos,out,vis,rfl,rfl,rfl,rfl⟩

def catalog (hs : List Header) (flags : Flags) : Option Catalog := do
  if let some c := ThorFrontCatalog.read hs flags then return c
  let groups ← hs.zipIdx.mapM fun (h,i) =>
    (ThorFrontCatalog.readFile h i).orElse (fun _ => packet ⟨hs,flags,[]⟩ i h)
  return ⟨hs,flags,groups.flatten⟩

theorem unchanged {hs flags c} (ok : ThorFrontCatalog.read hs flags = some c) :
    catalog hs flags = some c := by simp [catalog,ok]

end ThorParsedSurface
