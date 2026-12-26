import ThorOccurrenceReceipt

/- B2. Expand the indexed packet into the unique ordered syntax tree.
   No span search, preselected expression or user-provided child table.
   The bound is the packet cardinality, not a search cutoff. -/
namespace ThorParsedTree
open ThorOccurrenceProject
open ThorIndexFrontend
open ThorFrontResolve (rows)
open ThorFrontRoles (Parent Ordered)
open ThorOccurrenceScope (childIds)
set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

inductive Tree where
  | missing (id : Nat)
  | node (origin : Node) (sons : List Tree)

def Tree.id : Tree → Nat
  | .missing i => i
  | .node n _ => n.site.2

def Tree.info : Tree → Option Node
  | .missing _ => none
  | .node n _ => some n

def Tree.children : Tree → List Tree
  | .missing _ => []
  | .node _ sons => sons

def expand (ns : List Node) : Nat → Nat → Tree
  | 0,i => .missing i
  | k+1,i => match ns[i]? with
    | none => .missing i
    | some n => .node n (n.children.map (expand ns k))

def readTree (a : File) (i : Nat) := expand a.nodes a.nodes.length i

-- An independent characterization. Ids must be ALL the direct
-- children in packet order. Every child must satisfy the same rule.
inductive Matches (a : File) (w : Wire) : Nat → Tree → Prop where
  | here {i n ts} :
    a.nodes[i]? = some n → n.site = (a.ordinal,i) → w[i]? = some n.row →
    ts.map Tree.id = childIds w i →
    (∀ t ∈ ts, Matches a w t.id t) → Matches a w i (.node n ts)

theorem tracked {a w i t} (m : Matches a w i t) :
    t.id = i ∧ t.info = a.nodes[i]? ∧ t.info.map Node.row = w[i]? ∧
    t.children.map Tree.id = childIds w i ∧ ∀ u ∈ t.children, Matches a w u.id u := by
  cases m with
  | here got slot row kids all =>
    exact ⟨by simp [Tree.id,slot],got.symm,row.symm,kids,all⟩

theorem unique {a w i x} (m : Matches a w i x) {y} (n : Matches a w i y) : x = y := by
  induction m generalizing y with
  | @here i r xs h site row names _ ih =>
    cases n with
    | @here _ s ys k _ _ ids all =>
      rw [h] at k
      cases k
      suffices xs = ys by rw [this]
      have eq := names.trans ids.symm
      apply List.ext_getElem?
      intro j
      have both := congrArg (fun zs => zs[j]?) eq
      simp only [List.getElem?_map] at both
      cases hx : xs[j]? <;> cases hy : ys[j]? <;> simp [hx,hy] at both ⊢
      rename_i t u
      exact ih t (List.mem_of_getElem? hx) (both.symm ▸ all u (List.mem_of_getElem? hy) :
        Matches a w t.id u)

theorem assemble {a : File} {w : Wire} (order : Ordered w)
    (sites : ∀ i : Nat, i < w.length → ∃ n, a.nodes[i]? = some n ∧
      n.site = (a.ordinal,i) ∧ w[i]? = some n.row ∧ n.children = childIds w i)
    {k i : Nat} (hi : i < w.length) (enough : w.length ≤ i+k) :
    Matches a w i (expand a.nodes k i) := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    obtain ⟨n,h,site,row,ids⟩ := sites i hi
    have each (j) (m : j ∈ childIds w i) : Matches a w j (expand a.nodes k j) := by
      have lt := order j i (ThorOccurrenceScope.children.mp m)
      have bound := (List.mem_range.mp (List.mem_filter.mp m).1)
      exact ih bound (by omega)
    rw [expand,h]
    apply Matches.here h site row
    · rw [ids,List.map_map]
      exact List.map_congr_left (fun j m => (tracked (each j m)).1) |>.trans (List.map_id _)
    · rw [ids]
      intro t ht
      obtain ⟨j,m,rfl⟩ := List.mem_map.mp ht
      rw [(tracked (each j m)).1]
      exact each j m

theorem parsed {c : ThorFrontCatalog.Catalog} {f i : Nat} {h a} (pos : c.hs[f]? = some h)
    (seen : (project c)[f]? = some (f,h.source,.parsed a))
    (hi : i < (rows a.packet.1.input).length) :
    Matches a (rows a.packet.1.input) i (readTree a i) := by
  obtain ⟨_,_,_,v,eq⟩ := ThorOccurrenceProject.parsed pos seen
  have order := ThorFrontResolve.ordered v
  obtain ⟨_,_,sites,_⟩ := ThorOccurrenceReceipt.indexed pos seen
  have len := congrArg List.length sites
  simp only [List.length_map,List.length_range] at len
  apply assemble order _ hi (by omega)
  intro j bound
  have atRow := List.getElem?_eq_getElem bound
  obtain ⟨n,mem,id,r,_,_,kids,_⟩ := ThorOccurrenceReceipt.occurrence pos seen atRow
  obtain ⟨l,got⟩ := List.mem_iff_getElem?.mp mem
  have sl := congrArg (fun xs => xs[l]?) sites
  have lt := (List.getElem?_eq_some_iff.mp got).choose
  have same : l = j := by
    simp [got,id,List.getElem?_eq_getElem (show l < (List.range
      (rows a.packet.1.input).length).length by simp; omega)] at sl
    exact sl.symm
  have ord := congrArg File.ordinal eq
  subst l
  refine ⟨n,got,by rw [id,ord]; rfl,by rw [r,atRow],?_⟩
  generalize a.packet = p at *
  subst a
  simp only [build,List.getElem?_map,ThorOccurrenceRoles.atRow,atRow,Option.map_some,
    Option.some.injEq] at got
  subst n
  rfl

end ThorParsedTree
