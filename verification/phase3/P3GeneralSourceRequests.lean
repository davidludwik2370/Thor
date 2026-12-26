import P3GeneralSourceGraph

/- Express the file and import dependencies in the existing command
   protocol. No compiler dictionary or whole-world oracle is available
   in a Plan. An unresolved elaboration remains a missing result. -/
namespace Production.Standard.General.Source.Raw
open PartC (Platform Effect)
open ThorShipReads (World)
open Sequence.Fold
set_option autoImplicit false

namespace Replies
def target (c : Packages.Context) (dir : String) (x : Catalog.Guarded ThorFrontParse.Tree) :
    Option String := do
  let name ← Literal.unquote (header x.item).op
  let .project (.package p _) ← Imports.resolve c.lib c.roots dir name | none
  return p

def queries (c : Packages.Context) (page : Page) :=
  let (u,t) := page
  let rows := ((items u [] t []).getD []).filter (fun (x : Catalog.Guarded ThorFrontParse.Tree) => (header x.item).kind == "Import")
  rows.filterMap (target c u.file.dir)

private theorem sameList {α β : Type} {xs : List α} {f g : α → Option β}
    (agree : ∀ x ∈ xs, f x = g x) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons,List.mapM_cons,agree x List.mem_cons_self,
      ih (fun y mem => agree y (List.mem_cons_of_mem _ mem))]

variable {c : Packages.Context} {w v : World}

theorem file {page : Page} (hs)
    (same : ∀ p ∈ queries c page, w (.binding p) = v (.binding p)) :
    fileScope w c hs page = fileScope v c hs page := by
  rcases page with ⟨u,t⟩
  simp only [fileScope]
  cases found : items u [] t [] with
  | none => rfl
  | some xs =>
    simp only [Bind.bind,Option.bind_some]
    apply congrArg (fun result => Option.bind (globals u xs) fun names =>
      Option.bind result fun uses =>
        some (Catalog.File.mk (path u) (names.map (fun n => ⟨n.path,n.item.entry⟩)) uses))
    apply sameList
    intro x mem
    cases key : Literal.unquote (header x.item).op with
    | none => simp
    | some name =>
      have answer : provider w c hs u.file.dir name = provider v c hs u.file.dir name := by
        unfold provider
        cases route : Imports.resolve c.lib c.roots u.file.dir name with
        | none => rfl
        | some r =>
          cases r with
          | sdk => rfl
          | project r =>
            cases r with
            | single => rfl
            | package p mode =>
              have used : p ∈ queries c (u,t) := by
                simp only [queries,found,Option.getD_some]
                exact List.mem_filterMap.mpr ⟨x,mem,by simp [target,key,route]⟩
              simp only [Bind.bind,Option.bind_some,same p used]
      simp [answer]

theorem project {fs : Files}
    (same : ∀ p ∈ fs.flatMap (queries c), w (.binding p) = v (.binding p)) :
    catalog w c fs = catalog v c fs := by
  unfold catalog catalogWith
  cases headers fs with
  | none => rfl
  | some hs =>
    simp only [Bind.bind,Option.bind_some,List.append_nil]
    congr 1
    apply sameList
    intro h _
    have pages : (fs.filter (·.1.file.dir == h.dir)).mapM (fileScope w c hs) =
        (fs.filter (·.1.file.dir == h.dir)).mapM (fileScope v c hs) :=
      sameList fun page mem => file hs fun p used =>
        same p (List.mem_flatMap.mpr ⟨page,(List.mem_filter.mp mem).1,used⟩)
    rw [pages]

end Replies
end Production.Standard.General.Source.Raw
