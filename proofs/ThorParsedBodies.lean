import ThorParsedTree

/- A procedure's body, type and where clauses are distinct operands.
   A foreign declaration has no body. Derived nodes (including nested
   procedures and comprehension workers) retain their own positions. -/
namespace ThorParsedBodies
open ThorOccurrenceProject ThorParsedTree
open ThorOccurrenceReceipt (contexts proc)
open ThorIndexRoute (Span)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def span (t : Tree) := t.info.map (·.row.span)
def kind (t : Tree) := t.info.map (·.row.kind)

structure Procedure where
  origin : Node
  signatureTree : Tree
  implementation : Option Tree
  constraints : List Tree

def restore (d : Procedure) : Tree :=
  .node d.origin (d.signatureTree :: d.implementation.toList ++ d.constraints)

def identified (r : Node) (s : Tree) (body : Option Tree) (rest : List Tree) :=
  proc r.row && kind s == some "ProcedureType" &&
  r.row.wire.roles.lookup "type" == span s &&
  (body.all (fun t => kind t == some "Block")) &&
  r.row.wire.roles.lookup "body" == body.bind span &&
  (body.isSome || rest.isEmpty) &&
  (r.row.wire.groups.lookup "where").map (List.map some) == some (rest.map span)

def split : Tree → Option Procedure
  | .node n (s::ts) =>
    if (n.row.wire.roles.lookup "body").isSome then
      match ts with
      | [] => none
      | t::cs => if identified n s (some t) cs then some ⟨n,s,some t,cs⟩ else none
    else if identified n s none ts then some ⟨n,s,none,ts⟩ else none
  | _ => none

theorem reads {t d} (ok : split t = some d) :
    restore d = t ∧ identified d.origin d.signatureTree d.implementation d.constraints := by
  unfold split at ok
  repeat' first | split at ok | contradiction | cases ok; exact ⟨rfl,by assumption⟩

theorem complete {d : Procedure}
    (ok : identified d.origin d.signatureTree d.implementation d.constraints) :
    split (restore d) = some d := by
  rcases d with ⟨o,s,b,cs⟩
  cases b with
  | none =>
    change identified o s none cs = true at ok
    have x := ok
    simp [identified] at x
    have h : o.row.wire.roles.lookup "body" = none := by grind
    simp [split,restore,h,ok]
  | some t =>
    change identified o s (some t) cs = true at ok
    have x := ok
    simp [identified] at x
    have h : o.row.wire.roles.lookup "body" = span t := by grind
    have y : kind t = some "Block" := by grind
    have z : (span t).isSome := by
      unfold kind at y
      obtain ⟨n,m,_⟩ := Option.map_eq_some_iff.mp y
      simp [span,m]
    simp [split,restore,h,z,ok]

theorem authentic {t d a w i} (m : Matches a w i t) (ok : split t = some d) :
    d.origin.site = (a.ordinal,i) ∧
    Matches a w d.signatureTree.id d.signatureTree ∧
    (∀ body, d.implementation = some body → Matches a w body.id body) ∧
    ∀ v ∈ d.constraints, Matches a w v.id v := by
  rw [← (reads ok).1] at m
  cases m with
  | here _ pos _ _ valid =>
    refine ⟨pos,valid _ (by simp),?_,fun v h => valid v (by simp [h])⟩
    intro b hb
    exact valid b (by simp [hb])

-- Never use filterMap on fallible body construction. An unavailable
-- procedure keeps its source site, position, and error in the inventory.
abbrev Record := ThorOccurrenceRoles.Site × ThorOccurrenceChoice.State × Option Procedure
def build (a : File) (n : Node) : Record := (n.site,n.state,split (readTree a n.site.2))
def program (a : File) := (contexts a).map (build a)

theorem enumerated (a : File) :
    (program a).map Prod.fst = (a.nodes.filter (fun n => proc n.row)).map Node.site ∧
    (program a).map (·.2.1) = (contexts a).map Node.state := by
  simp [program,build,contexts,Function.comp_def]

theorem declaration {c : ThorFrontCatalog.Catalog} {f : Nat} {h a}
    (pos : c.hs[f]? = some h)
    (seen : (project c)[f]? = some (f,h.source,.parsed a))
    {site state d} (found : (site,state,some d) ∈ program a) :
    site = d.origin.site ∧ site.1 = f ∧ d.origin.state = state ∧
    restore d = readTree a site.2 ∧
    Matches a (ThorFrontResolve.rows a.packet.1.input) site.2 (restore d) ∧
    ∀ body, d.implementation = some body →
      Matches a (ThorFrontResolve.rows a.packet.1.input) body.id body := by
  obtain ⟨n,member,yes⟩ := List.mem_map.mp found
  simp only [build,Prod.mk.injEq] at yes
  rcases yes with ⟨rfl,rfl,ok⟩
  obtain ⟨_,_,sites,_⟩ := ThorOccurrenceReceipt.indexed pos seen
  obtain ⟨i,k⟩ := List.mem_iff_getElem?.mp (List.mem_filter.mp member).1
  have b := (List.getElem?_eq_some_iff.mp k).choose
  have len := congrArg List.length sites
  simp only [List.length_map,List.length_range] at len
  rw [len] at b
  have idx := congrArg (fun xs => xs[i]?) sites
  simp [k,List.getElem?_eq_getElem (show i < (List.range
    (ThorFrontResolve.rows a.packet.1.input).length).length by simpa)] at idx
  have m := ThorParsedTree.parsed pos seen b
  have id : n.site.2 = i := by rw [idx]
  rw [← id] at m
  have restoreEq := (reads ok).1
  have origin := (tracked m).2.1
  rw [← restoreEq,id,k] at origin
  have o : d.origin = n := Option.some.inj origin
  exact ⟨by rw [o],by rw [idx],by rw [o],restoreEq,restoreEq.symm ▸ m,
    (authentic m ok).2.2.1⟩

end ThorParsedBodies
