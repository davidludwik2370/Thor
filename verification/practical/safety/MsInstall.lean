import MsEntry

namespace Practical.Memory.Install
open PartC Production Production.Standard
open Production.Standard.General hiding origin
open History Safety Flow Practical.Cleanup Program Publication Practical.Calls
set_option autoImplicit false

-- The destination of an uninspected descendant is a temporary. It has
-- no independent name in the caller until a later binding. Publishing its
-- enclosing value still needs every embedded pointer and its saved ticket.
def namedAt : Place → Bool
  | .temp _ => false
  | _ => true

def bills (k : Resume.Caller) (out : Proposal) : Pure.Ledger :=
  ((out.links.filter (fun l => namedAt (k.dest l.path))).map fun l =>
     ⟨origin l.sent.published.base,source (k.dest l.path)⟩) ++ k.pending

abbrev Edge := (Ref × Nat) × Handle

def children (out : Proposal) (l : Link) : List Edge :=
  let base := l.sent.published.base
  let items := ((cell out.caller base).map Value.references).getD []
  items.filterMap fun (offset,r) =>
    (out.links.find? fun child => child.sent.published.base == r).map fun child =>
      ((base,offset),issued child.sent.published child.sent.published.base.object)

def slots (k : Resume.Caller) (out : Proposal) : Program.Store :=
  {Resume.load k out with edges := out.links.flatMap (children out) ++ k.saved.edges}

variable {k : Resume.Caller} {out : Proposal} {h final : Heap} {vs} {ds : Pure.Ledger}

theorem prior {d} (pending : d ∈ k.pending) : d ∈ bills k out :=
  List.mem_append_right _ pending

theorem storedEdge {r j v} (saved : ((r,j),v) ∈ out.links.flatMap (children out)) :
    ∃ parent ∈ out.links, ∃ child ∈ out.links, ∃ raw,
      parent.sent.published.base = r ∧ cell out.caller r = some raw ∧
      (j,v.window.base) ∈ raw.references ∧ v.window = child.sent.published ∧
      v.epoch = child.sent.published.owner := by
  obtain ⟨l,outer,hit⟩ := List.mem_flatMap.mp saved
  unfold children at hit
  cases found : cell out.caller l.sent.published.base with
  | none => simp [found] at hit
  | some raw =>
    simp only [found,Option.map_some,Option.getD_some] at hit
    obtain ⟨⟨off,ref⟩,inside,placed⟩ := List.mem_filterMap.mp hit
    obtain ⟨child,located,stored⟩ := Option.map_eq_some_iff.mp placed
    cases stored
    have foundRef : child.sent.published.base == ref := List.find?_some (p := fun child : Link => child.sent.published.base == ref) located
    have eq := beq_iff_eq.mp foundRef
    exact ⟨l,outer,child,List.mem_of_find?_eq_some located,raw,rfl,found,
      by change (_,child.sent.published.base) ∈ _; rw [eq]; exact inside,rfl,rfl⟩

theorem namedChild (good : Publication.accepts h final vs ds out)
    {p r} (seen : At out.caller out.results p r) (bound : namedAt (k.dest p)) :
    ∃ d ∈ bills k out, d.generation = origin r ∧ d.atName = source (k.dest p) := by
  have ok := ready good
  obtain ⟨l,mem,rfl,rfl⟩ := coveredRight ok.start ok.deep seen
  exact ⟨_,List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨mem,bound⟩)),rfl,rfl⟩

-- A hidden row still belongs to the graph. Giving it a name later
-- goes through Pure.Settlement.newName at that exact action.
theorem hidden (good : Publication.accepts h final vs ds out)
    {p r} (seen : At out.caller out.results p r) (unseen : namedAt (k.dest p) = false)
    (d : Pure.Debt) (new : d ∈ bills k out) (fresh : d ∉ k.pending) :
    d.generation ≠ origin r := by
  have ok := ready good
  obtain ⟨l,mem,rfl,rfl⟩ := coveredRight ok.start ok.deep seen
  obtain ⟨link,inc,rfl⟩ := List.mem_map.mp ((List.mem_append.mp new).resolve_right fresh)
  obtain ⟨inside,visible⟩ := List.mem_filter.mp inc
  have distinct : (out.links.map (fun z => origin z.sent.published.base)).Nodup := by
    simpa [Publication.deliver,Function.comp_def] using ok.paid.separate
  intro same
  have eq := single distinct inside mem same
  rw [eq,unseen] at visible
  contradiction

end Practical.Memory.Install
