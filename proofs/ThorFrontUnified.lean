import ThorFrontProject

/- One input. Both cold and reloaded runs must agree on source bytes,
   AST and frame identities, all name queries, all reachable specializations
   and their typed use sites. Re-derive lexical uses from body descendants
   rather than trusting the list of positions supplied by either resolver. -/
namespace ThorFrontUnified
open ThorFrontFiles ThorFrontDiscovery ThorFrontCatalog ThorFrontProject
open ThorFrontCompose ThorFrontApply ThorFrontBodies

structure Evidence where
  exports : List (Option Export)
  trace : Answers
  deriving DecidableEq

structure Run where
  first : Report
  again : Report
  data : Evidence
  deriving DecidableEq

def expected (c : Catalog) (p : Project) : Evidence := ⟨exportOf c p,replay c p⟩

def matchesRow (p : Project) (answers : Answers) (r : Row) :=
  decide (bodyLinks p answers r.proc = some r.links)

def agree (p : Project) (answers : Answers) (ns : Nodes)
    (paths : List (String × Bool)) (r : Report) :=
  decide (r.paths = paths) && compareRows ns r.rows && r.rows.all (matchesRow p answers)

def reports (a b : Run) := [a.first,a.again,b.first,b.again]

def verify (img : Image) (root : String) (flags : Flags) (a b : Run) :
    Option (World × Nodes × Project) := do
  let (w,ns) ← check img root flags a.first
  let p ← collect w.catalog
  let data := expected w.catalog p
  guard (decide (a.data = data ∧ b.data = data))
  guard ((reports a b).all (agree p data.trace ns a.first.paths))
  return (w,ns,p)

def accepts (img root flags a b) := (verify img root flags a b).isSome

theorem components {img root flags a b w ns p}
    (ok : verify img root flags a b = some (w,ns,p)) :
    check img root flags a.first = some (w,ns) ∧ collect w.catalog = some p ∧
    a.data = expected w.catalog p ∧ b.data = expected w.catalog p ∧
    ∀ r ∈ reports a b, r.paths = a.first.paths ∧ compareRows ns r.rows = true ∧
      ∀ row ∈ r.rows, bodyLinks p (replay w.catalog p) row.proc = some row.links := by
  simp [verify,guard,Option.bind_eq_some_iff,agree,matchesRow] at ok
  obtain ⟨x,y,h,z,hz,⟨aa,bb⟩,all,rfl,rfl,rfl⟩ := ok
  exact ⟨h,hz,aa,bb,fun r hr => all r hr⟩

theorem deterministic {img root flags a b a' b' w ns p w' ns' p'}
    (ok : verify img root flags a b = some (w,ns,p))
    (other : verify img root flags a' b' = some (w',ns',p')) :
    w = w' ∧ ns = ns' ∧ p = p' ∧ a.data = a'.data ∧ b.data = b'.data := by
  obtain ⟨chk,idx,eq,eq',_⟩ := components ok
  obtain ⟨chk₂,idx₂,eq₂,eq₂',_⟩ := components other
  obtain ⟨rfl,rfl⟩ := ThorFrontClosure.unique chk chk₂
  have h := Option.some.inj (idx.symm.trans idx₂)
  subst p'
  exact ⟨rfl,rfl,rfl,eq.trans eq₂.symm,eq'.trans eq₂'.symm⟩

theorem image {img root flags a b w ns p}
    (ok : verify img root flags a b = some (w,ns,p)) :
    ∃ dirs, ThorFrontGraph.packages img root = some dirs ∧
      (∀ dir, dir ∈ dirs ↔ ThorFrontWalk.Reached (graph img) root dir) ∧
      ThorFrontGraph.headers img dirs = some w.catalog.hs ∧
      w.catalog.flags = flags ∧ a.first.paths = ThorFrontGraph.filesOf w.catalog.hs := by
  obtain ⟨dirs,hs,c,paths,reached,headers,listed,raw,built,_⟩ := certificate (components ok).1
  have same : w.catalog = c := by
    simp only [assemble,bind,Option.bind_eq_some_iff] at built
    obtain ⟨_,_,_,_,_,_,_,_,_,_,eq⟩ := built
    cases eq
    rfl
  rw [same]
  simp [ThorFrontCatalog.read,Option.bind_eq_some_iff] at raw
  obtain ⟨_,_,rfl⟩ := raw
  exact ⟨dirs,paths,reached,headers,rfl,listed⟩

theorem file {img root flags a b w ns p f h}
    (ok : verify img root flags a b = some (w,ns,p)) (position : w.catalog.hs[f]? = some h)
    (on : h.active = true) :
    ∃ packet, ThorFrontParse.forFile h.source.name false h.source.raw = some packet ∧
      ThorFrontResolve.valid h.source.raw (ThorFrontResolve.rows packet.input) = true ∧
      fetch p f = some (index w.catalog f packet) ∧
      ∀ run ∈ [a,b], run.data.exports[f]? =
        some (some ⟨h.source.raw,packet,shape (index w.catalog f packet)⟩) := by
  obtain ⟨_,built,left,right,_⟩ := components ok
  obtain ⟨t,src,good,member,out⟩ := activeFile built position on
  refine ⟨t,src,good,member,?_⟩
  intro run mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · rw [left]; exact out
  · rw [right]; exact out

theorem lookup {img root flags a b w ns p k} (ok : verify img root flags a b = some (w,ns,p))
    (site : k ∈ sites p) :
    ∀ run ∈ [a,b], ∀ v, (k,v) ∈ run.data.trace ↔ resolve w.catalog p k = v := by
  obtain ⟨_,_,left,right,_⟩ := components ok
  intro run mem v
  have eq : run.data = expected w.catalog p := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact left
    · exact right
  rw [eq]
  exact ⟨fun h => traced h,fun h => h ▸ covers site⟩

theorem bindings {img root flags a b w ns p k}
    (ok : verify img root flags a b = some (w,ns,p)) (reach : Reached w k) :
    ∃ t, analyze w k = some t ∧ ∀ report ∈ reports a b, ∃ row ∈ report.rows,
      agrees k t row ∧ bodyLinks p a.data.trace k.proc = some row.links ∧
      bodyLinks p b.data.trace k.proc = some row.links ∧
      (∀ ref, ref ∈ row.links ↔ ref ∈ t.refs) ∧
      ∀ u ∈ t.uses, Reached w (next k u) := by
  obtain ⟨chk,_,left,right,all⟩ := components ok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,closed,keys,_⟩ := certificate chk
  obtain ⟨⟨j,t⟩,present,eq⟩ := List.mem_map.mp ((keys k).mpr reach)
  change j = k at eq
  subst j
  have checked := (closed k t present).1
  refine ⟨t,checked,?_⟩
  intro r member
  obtain ⟨_,rows,links⟩ := all _ member
  obtain ⟨row,mem,h⟩ := (aligned rows).2.1 k t present
  have same : row.proc = k.proc := by simp [agrees] at h; exact h.1.1
  rw [left,right]
  refine ⟨row,mem,h,?_,?_,exactLinks h,fun _ hit => .edge reach checked hit⟩ <;>
    rw [← same] <;> exact links _ mem

end ThorFrontUnified
