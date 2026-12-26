import ThorPackage
import ThorFrontBytes

namespace ThorFrontPackage
open ThorInput ThorPackage

theorem image {α β : Type} {xs : List α} {ys : List β} {f : α → Option β}
    (h : xs.mapM f = some ys) (y : β) :
    y ∈ ys ↔ ∃ x ∈ xs, f x = some y := by
  induction xs generalizing ys with
  | nil =>
    cases h
    simp
  | cons a xs ih =>
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff] at h
    obtain ⟨b,hb,bs,hs,eq⟩ := h
    cases eq
    simp [ih hs,hb,eq_comm]

theorem selected {c fs b} (h : read c fs = some b) (u : ThorPackage.Unit) :
    u ∈ b.units ↔ ∃ f ∈ fs, inspect c f = some (some u) := by
  simp only [ThorPackage.read,bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,us,hfiles,_,_,plans,_,eq⟩ := h
  cases eq
  simp [List.mem_filterMap,image hfiles]

theorem prepared {c fs b} (h : read c fs = some b) (p : Plan) :
    p ∈ b.plans ↔ ∃ u ∈ b.units, prepare b.units u = some p := by
  simp only [ThorPackage.read,bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,us,_,_,_,plans,hplans,eq⟩ := h
  cases eq
  exact image hplans _

theorem inspected {c f u} (h : inspect c f = some (some u)) :
    u.file = f ∧ f.selected = true ∧ ∃ skip, classify c f = some (true,skip) ∧
      scan (f.raw.drop skip) skip [] [] = some u.tokens := by
  simp only [inspect,bind,Option.bind_eq_some_iff] at h
  obtain ⟨⟨on,skip⟩,hc,h⟩ := h
  cases on <;> simp [guard,Option.bind_eq_some_iff] at h
  obtain ⟨sel,tokens,ht,rest,_,hr⟩ := h
  cases rest with
  | nil => contradiction
  | cons a tail =>
    simp only [Option.bind_eq_some_iff] at hr
    obtain ⟨_,_,_,_,_,_,_,_,_,_,eq⟩ := hr
    cases eq
    exact ⟨rfl,sel,skip,hc,ht⟩

theorem active {c fs b u} (h : read c fs = some b) (hu : u ∈ b.units) :
    u.file ∈ fs ∧ u.file.selected = true ∧ fileEnabled c u.file = true := by
  obtain ⟨f,hf,ok⟩ := (selected h u).mp hu
  obtain ⟨rfl,sel,skip,hc,_⟩ := inspected ok
  refine ⟨hf,sel,?_⟩
  cases off : fileEnabled c u.file with
  | true => rfl
  | false => exact False.elim (inactive_suffix off hc)

theorem spelled {c fs b u t} (h : read c fs = some b) (hu : u ∈ b.units)
    (ht : t ∈ u.tokens) (nonsemi : t.text ≠ [59]) :
    ThorFrontBytes.Spelled u.file.raw t := by
  obtain ⟨f,_,ok⟩ := (selected h u).mp hu
  obtain ⟨rfl,_,skip,_,hs⟩ := inspected ok
  have limit : skip ≤ u.file.raw.length := by
    apply Nat.le_of_not_lt
    intro tooFar
    rw [List.drop_eq_nil_of_le (Nat.le_of_lt tooFar)] at hs
    have empty : u.tokens = [] := (Option.some.inj hs.symm)
    simp [empty] at ht
  have start : ThorFrontBytes.Cursor u.file.raw (u.file.raw.drop skip) skip [] :=
    ⟨u.file.raw.take skip,by simp [Nat.min_eq_left limit]⟩
  exact (ThorFrontBytes.exactScan start (by intro x hx; contradiction) hs t ht).resolve_left nonsemi

theorem preparedScope {us u p} (hp : prepare us u = some p) :
    p.unit = u ∧ ∃ names, aliases us u = some names ∧ p.links = scope us u names := by
  simp only [prepare,bind,Option.bind_eq_some_iff] at hp
  obtain ⟨names,h,_,_,_,_,_,_,_,_,eq⟩ := hp
  cases eq
  exact ⟨rfl,names,h,rfl⟩

def Exported (us : List ThorPackage.Unit) (dir qualifier : Bytes) (b : Binding) : Prop :=
  ∃ u ∈ us, u.file.dir = dir ∧ b.decl ∈ u.decls ∧
    b.owner = u.file.src ∧ b.spelling = qualifier ++ b.decl.name

theorem exportOrigin {us dir qualifier b} :
    b ∈ exports us dir qualifier ↔ Exported us dir qualifier b := by
  simp only [exports,members,List.mem_flatMap,List.mem_filter,List.mem_map,beq_iff_eq]
  constructor
  · rintro ⟨u,⟨hu,hd⟩,d,hm,rfl⟩
    exact ⟨u,hu,hd,hm,rfl,rfl⟩
  · rintro ⟨u,hu,hd,hm,ho,hs⟩
    exact ⟨u,⟨hu,hd⟩,b.decl,hm,by rw [← ho,← hs]⟩

def Available (us : List ThorPackage.Unit) (u : ThorPackage.Unit)
    (names : List (Bytes × Bytes)) (b : Binding) : Prop :=
  Exported us u.file.dir [] b ∨ ∃ pair ∈ names,
    Exported us pair.2 (pair.1 ++ [46]) b ∨
    Exported us pair.2 [] b ∧ (pair.1 ∈ u.header.opened ∨
      ∃ edge ∈ u.header.imports, edge.folder = pair.2 ∧ edge.includes b.spelling = true)

theorem exactScope {us u names b} :
    b ∈ scope us u names ↔ Available us u names b := by
  simp only [scope,Available,List.mem_append,List.mem_flatMap,exportOrigin,List.mem_filter,
    ThorPackage.visible,Bool.or_eq_true,List.contains_iff_mem,List.any_eq_true,Bool.and_eq_true,beq_iff_eq]

theorem package {c fs b p} (h : read c fs = some b) (hp : p ∈ b.plans) :
    p.unit.file ∈ fs ∧ fileEnabled c p.unit.file = true ∧
      ∃ names, aliases b.units p.unit = some names ∧
        ∀ link, link ∈ p.links ↔ Available b.units p.unit names link := by
  obtain ⟨u,hu,ok⟩ := (prepared h p).mp hp
  obtain ⟨rfl,names,hn,eq⟩ := preparedScope ok
  have a := active h hu
  exact ⟨a.1,a.2.2,names,hn,fun link => by rw [eq]; exact exactScope⟩

end ThorFrontPackage
