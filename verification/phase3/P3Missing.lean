import P3PackageSyntax

/- Diagnose a negative binding at the original import. Discovery checks the
   paths in a directory before descending into the first child. Thus a
   later sibling can be the first diagnostic even though it never reaches
   the head of the depth-first queue. Earlier successful observations
   include aliases and repeated requests. -/
namespace Production.Standard.Packages.Missing
open PartC
open ThorShipReads (World run)
open ThorFrontDiscovery (Entry)
set_option autoImplicit false

abbrev Origin := String × Site

def cause (edge : Origin) : Cause := ⟨"read","missing-package",edge.2,[]⟩

def source (c : Context) (files : List Entry) : Option (List Origin) := do
  let ps ← files.mapM (page c)
  return ps.flatMap fun s => s.imports.map fun edge => (edge.path,edge.location)

-- Unknown responses are never evidence of absence.
def first : List Origin → ThorShipReads.Task (Option Origin)
  | [] => .done none
  | edge::es => .ask (.binding edge.1) fun
    | .resolved _ => first es
    | .missing => .done (some edge)
    | _ => .fail

def Found (w : World) (e : Origin) := ∃ dir, w (.binding e.1) = some (.resolved dir)

theorem ordered {w edges e} :
    run w (first edges) = some (some e) ↔
    ∃ prior rest, edges = prior ++ e::rest ∧
      (∀ a ∈ prior, Found w a) ∧ w (.binding e.1) = some .missing := by
  induction edges with
  | nil => simp [first,run]
  | cons a es ih =>
    constructor
    · rw [first,run]
      intro read
      obtain ⟨v,answer,next⟩ := Option.bind_eq_some_iff.mp read
      cases v with
      | missing => cases next; exact ⟨[],es,rfl,by simp,answer⟩
      | resolved dir =>
        obtain ⟨prior,rest,eq,ok,bad⟩ := ih.mp next
        refine ⟨a::prior,rest,by rw [eq]; rfl,?_,bad⟩
        intro b mem
        rcases List.mem_cons.mp mem with rfl | h
        · exact ⟨dir,answer⟩
        · exact ok _ h
      | _ => contradiction
    · rintro ⟨prior,rest,eq,ok,bad⟩
      cases prior with
      | nil =>
        cases eq
        simp [first,run,bad]
      | cons b bs =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj eq
        obtain ⟨dir,hit⟩ := ok _ List.mem_cons_self
        rw [first,run,hit]
        exact ih.mpr ⟨bs,rest,rfl,fun j h => ok _ (List.mem_cons_of_mem _ h),bad⟩

theorem complete {w : World} {edges : List Origin} :
    run w (first edges) = some none ↔ ∀ e ∈ edges, Found w e := by
  induction edges with
  | nil => simp [first,run]
  | cons e es ih =>
    simp only [first,run,List.forall_mem_cons]
    constructor
    · intro read
      obtain ⟨v,answer,next⟩ := Option.bind_eq_some_iff.mp read
      cases v with
      | resolved dir => exact ⟨⟨dir,answer⟩,ih.mp next⟩
      | _ => cases next
    · rintro ⟨⟨dir,hit⟩,ok⟩
      rw [hit]
      exact ih.mpr ok

end Production.Standard.Packages.Missing
