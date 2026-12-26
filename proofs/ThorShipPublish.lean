import ThorIndexPublish
import ThorPrintBoundary

namespace ThorShipPublish
open ThorInput (Bytes)
open ThorIndexPublish (Disk Files Domain publish requested)
open ThorPrintBoundary (Output)
open ThorPrintOrigins (Image text rows)

abbrev Tree := List (Bytes × Bytes)
def image (fs : Tree) : Files := fun p => fs.lookup p
def names (fs : Tree) := fs.map Prod.fst
def path (dir file : String) := ThorPrintSyntax.bytes (dir ++ "/" ++ file)
def emit (img : Image) (fs : List Output) : Tree :=
  fs.map fun (dir,file,form) => (path dir file,(rows img form).flatMap Prod.fst)

-- A projected source or map may never silently replace a different product.
theorem retrieve {fs : Tree} {p raw} (distinct : (names fs).Nodup) (has : (p,raw) ∈ fs) :
    image fs p = some raw := by
  induction fs with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨q,y⟩ := a
    rw [names,List.map_cons,List.nodup_cons] at distinct
    rcases List.mem_cons.mp has with eq|mem
    · cases eq; simp [image]
    · have ne : p ≠ q := fun same => distinct.1 (same ▸ List.mem_map.mpr ⟨(p,raw),mem,rfl⟩)
      simpa [image,List.lookup,beq_eq_false_iff_ne.mpr ne] using ih distinct.2 mem

theorem installed {want : Files} (d p b) (present : want p = some b) :
    (publish d want).files p = some b := by
  rw [ThorIndexPublish.complete,present]; cases d.owned p <;> rfl

-- Native verification enumerates Odin package entries and checks their
-- identities one-to-one. This list is the *observed* directory after
-- publication. A missing item or unrequested extra causes a failed build.
def Listed (scope : Domain) (d : Disk) (seen : List Bytes) :=
  ∀ p, p ∈ seen ↔ scope p = true ∧ (d.files p).isSome = true

def check (scope : Domain) (want : Files) (seen : List Bytes) :=
  seen.all (fun p => scope p && (want p).isSome)

theorem exact {scope want seen d}
    (listed : Listed scope (publish d want) seen) (checked : check scope want seen)
    (p) (inside : scope p = true) : (publish d want).files p = want p := by
  cases hw : want p with
  | some b => exact installed d p b hw
  | none =>
    cases h : (publish d want).files p with
    | none => rfl
    | some b =>
      have mem := (listed p).mpr ⟨inside,by simp [h]⟩
      have c := List.all_eq_true.mp checked p mem
      simp [hw] at c

theorem available {scope want seen d}
    (past : ThorIndexPublish.History scope d)
    (listed : Listed scope (publish d want) seen) : check scope want seen = true := by
  apply List.all_eq_true.mpr
  intro p hp
  obtain ⟨active,h⟩ := (listed p).mp hp
  rw [(ThorIndexPublish.retry past want).2 p active] at h
  exact Bool.and_eq_true_iff.mpr ⟨active,h⟩

theorem nested {scope d} (past : ThorIndexPublish.History scope d)
    (first second mask mask' final seen)
    (listing : Listed scope (publish (ThorIndexPublish.between
       (ThorIndexPublish.between d first mask) second mask') final) seen) :
    check scope final seen = true :=
  available (.stop (.stop past first mask) second mask') listing

theorem leftover {scope d want seen p b} (inside : scope p = true)
    (foreign : d.owned p = false) (old : d.files p = some b) (absent : want p = none)
    (listed : Listed scope (publish d want) seen) :
    (publish d want).files p = some b ∧ check scope want seen = false := by
  have kept : (publish d want).files p = some b := by
    rw [ThorIndexPublish.complete,foreign,absent]; exact old
  refine ⟨kept,Bool.eq_false_iff.mpr (fun h => ?_)⟩
  rw [exact listed h p inside,absent] at kept
  contradiction

theorem product {d : Disk} {img fs aux dir file x}
    (nd : (names (emit img fs ++ aux)).Nodup) (mem : (dir,file,x) ∈ fs) :
    (publish d (image (emit img fs ++ aux))).files (path dir file) = some (text img x) := by
  apply installed
  apply retrieve nd
  apply List.mem_append_left
  exact List.mem_map.mpr ⟨(dir,file,x),mem,by simp [ThorPrintOrigins.unchanged]⟩

theorem auxiliary {d : Disk} {img fs aux p b}
    (nd : (names (emit img fs ++ aux)).Nodup) (mem : (p,b) ∈ aux) :
    (publish d (image (emit img fs ++ aux))).files p = some b :=
  installed _ _ _ (retrieve nd (List.mem_append_right _ mem))

end ThorShipPublish
