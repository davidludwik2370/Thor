import ThorProjectBindings

/- Only reachable packages are required. Missing roots, empty active
   packages and dangling edges fail the same existence rule. Test the
   validity of the emitted interfaces against a declarative file rule. -/
namespace ThorProjectLink
open ThorProjectUnits ThorProjectPaths ThorProjectGraph ThorProjectScope
open ThorProjectBindings (namespaces reserved)
set_option maxHeartbeats 2400000

def live (ps : List Packet) (root : Dir) :=
  ps.filter fun p => (closure (graph ps) root).contains p.dir

theorem reachable (ps root u) :
    u ∈ live ps root ↔ u ∈ ps ∧ Reaches (graph ps) root u.dir := by
  simp [live,exact_closure]

theorem followed {ps root u} (h : u ∈ live ps root) {i} (m : i ∈ u.imports) :
    Reaches (graph ps) root i.dest := by
  obtain ⟨inPs,reach⟩ := (reachable ..).mp h
  exact .step reach ((dependency ..).mpr
    ⟨u,List.mem_filter.mpr ⟨inPs,by simp⟩,i,m,rfl⟩)

theorem whole {ps root d} (h : Reaches (graph ps) root d) :
    members (live ps root) d = members ps d := by
  have eq : (fun p : Packet => (p.dir == d) && (closure (graph ps) root).contains p.dir) =
      (fun p : Packet => p.dir == d) := by
    funext p
    by_cases e : p.dir = d
    · simp [e,exact_closure,h]
    · simp [e]
  simp only [members,live,List.filter_filter,eq]

theorem complete_api {ps root u i} (h : u ∈ live ps root) (m : i ∈ u.imports) :
    emit (live ps root) i.dest = surface ps i.dest := by
  simp only [interface,surface,whole (followed h m)]

def CheckFile (ps : List Packet) (u : Packet) :=
  u.valid = true ∧ u.packageName ≠ "" ∧
  (u.active.map Entry.site).Nodup ∧
  (∀ i ∈ u.imports, ∀ ns, i.opened = .names ns →
    ∀ n ∈ ns, ∃ x ∈ (surface ps i.dest).values, x.name = n) ∧
  (namespaces u).Nodup ∧ (names u.active ++ reserved (surface ps) u).Nodup

def checkFile (ps : List Packet) (u : Packet) :=
  u.valid && u.packageName != "" && decide (u.active.map Entry.site).Nodup &&
    ThorProjectBindings.check (emit ps) u

theorem files (ps u) : checkFile ps u ↔ CheckFile ps u := by
  have rule (i : Edge) : existsAll (surface ps i.dest) i.opened ↔
      ∀ ns, i.opened = .names ns → ∀ n ∈ ns, ∃ x ∈ (surface ps i.dest).values, x.name = n := by
    cases i.opened <;> simp [existsAll,names]
  simp only [checkFile,CheckFile,ThorProjectBindings.check,interface,Bool.and_eq_true,
    decide_eq_true_eq,List.all_eq_true,rule,bne_iff_ne,and_assoc]

def CheckDir (ps : List Packet) (d : Dir) :=
  let us := members ps d
  us ≠ [] ∧ (∀ a ∈ us, ∀ b ∈ us, a.packageName = b.packageName) ∧
  (names ((us.flatMap Packet.active).filter Entry.shared)).Nodup ∧
  ¬ ∃ e ∈ next (graph ps) d, Reaches (graph ps) e d

def checkDir (ps : List Packet) (d : Dir) :=
  let us := members ps d
  !us.isEmpty && us.all (fun a => us.all fun b => a.packageName == b.packageName) &&
    decide (names ((us.flatMap Packet.active).filter Entry.shared)).Nodup &&
    !cyclic (graph ps) d

theorem packages (ps d) : checkDir ps d ↔ CheckDir ps d := by
  simp [checkDir,CheckDir,and_assoc,← cycle]

def Valid (ps : List Packet) (r : Dir) :=
  ((live ps r).map Packet.id).Nodup ∧
  (∀ d, Reaches (graph ps) r d → CheckDir ps d) ∧
  ∀ u ∈ ps, Reaches (graph ps) r u.dir → CheckFile ps u

def admit (ps : List Packet) (root : Dir) :=
  decide ((live ps root).map Packet.id).Nodup &&
  (closure (graph ps) root).all (checkDir ps) &&
  (live ps root).all (checkFile ps)

theorem accepted (ps root) : admit ps root ↔ Valid ps root := by
  simp only [admit,Valid,Bool.and_eq_true,and_assoc,List.all_eq_true,decide_eq_true_eq,
    exact_closure,reachable,files,packages,and_imp]

theorem supplied {ps r} (ok : Valid ps r) {u} (h : u ∈ live ps r)
    {i} (m : i ∈ u.imports) :
    ∃ p ∈ live ps r, p.dir = i.dest ∧ p.valid := by
  have t := followed h m
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ (ok.2.1 _ t).1
  obtain ⟨inside,e⟩ := List.mem_filter.mp hp
  have eq := eq_of_beq e
  have reach : Reaches (graph ps) r p.dir := eq.symm ▸ t
  exact ⟨p,(reachable ..).mpr ⟨inside,reach⟩,eq,(ok.2.2 p inside reach).1⟩

theorem acyclic {ps r} (ok : Valid ps r) {u} (h : u ∈ live ps r)
    {i} (m : i ∈ u.imports) : ¬ Reaches (graph ps) i.dest u.dir := by
  obtain ⟨inside,reach⟩ := (reachable ..).mp h
  exact fun back => (ok.2.1 _ reach).2.2.2
    ⟨i.dest,(dependency ..).mpr ⟨u,List.mem_filter.mpr ⟨inside,by simp⟩,i,m,rfl⟩,back⟩

def project (c roots fs r) :=
  let ps := load c roots fs
  if admit ps r then some (live ps r) else none

theorem decision (c roots fs r out) : project c roots fs r = some out ↔
    Valid (read c roots fs) r ∧ live (read c roots fs) r = out := by
  simp [project,snapshot,accepted]

theorem rejection (c roots fs r) :
    project c roots fs r = none ↔ ¬ Valid (read c roots fs) r := by
  simp [project,snapshot,accepted]

theorem source_file {c roots fs r out} (ok : project c roots fs r = some out) (u) :
    u ∈ out ↔ (∃ f ∈ fs, ThorProjectConfig.Enabled c f.header ∧ source c roots f = u) ∧
      Reaches (graph (read c roots fs)) r u.dir := by
  rw [← ((decision ..).mp ok).2,reachable,← included,snapshot]


def unitAt (ps : List Packet) (id : Nat) :=
  ps.find? fun u => u.id == id

theorem identified {ps : List Packet} (nd : (ps.map Packet.id).Nodup) (p : Packet) :
    unitAt ps p.id = some p ↔ p ∈ ps := by
  constructor
  · exact List.mem_of_find?_eq_some
  induction ps with
  | nil => simp
  | cons u ps ih =>
    simp only [List.map_cons,List.nodup_cons] at nd
    intro m
    rcases List.mem_cons.mp m with e|rest
    · subst u; simp [unitAt]
    · have ne : u.id ≠ p.id := fun e => nd.1 (List.mem_map.mpr ⟨p,rest,e.symm⟩)
      simp [unitAt,ne] at *
      exact ih nd.2 rest

theorem unique_file {ps r} (ok : Valid ps r) {u v}
    (a : u ∈ live ps r) (b : v ∈ live ps r) (e : u.id = v.id) : u = v := by
  have f := (identified ok.1 u).mpr a
  rw [e,(identified ok.1 v).mpr b] at f
  exact (Option.some.inj f).symm

end ThorProjectLink
