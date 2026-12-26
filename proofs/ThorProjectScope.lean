import ThorProjectUnits

/- Construct interfaces in file order, independently of the traversal
   order of the dependency graph. Imports never become declarations. -/
namespace ThorProjectScope
open ThorProjectUnits ThorProjectPaths
set_option maxHeartbeats 1800000

structure Interface where
  values : List Entry
  reserved : List String
  deriving DecidableEq

def names (xs : List Entry) := xs.map Entry.name

def surface (ps : List Packet) (d : Dir) : Interface :=
  let files := members ps d
  ⟨(files.flatMap Packet.active).filter Entry.visible,
   (names ((files.flatMap Packet.possible).filter Entry.visible)).eraseDups⟩

-- The target builds each package incrementally from per-file public rows.
def gather (d : Dir) (rows : Packet → List Entry) : List Packet → List Entry
  | [] => []
  | p::ps =>
    let rest := gather d rows ps
    if p.dir = d then (rows p).filter Entry.visible ++ rest else rest

theorem collected (d rows ps) :
    gather d rows ps = ((members ps d).flatMap rows).filter Entry.visible := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    unfold members at *
    by_cases eq : p.dir = d <;> simp [eq,gather,ih]

def emit (ps : List Packet) (d : Dir) : Interface :=
  ⟨gather d Packet.active ps,(names (gather d Packet.possible ps)).eraseDups⟩

theorem interface (ps) : emit ps = surface ps := by
  funext d
  simp only [emit,surface,collected]

theorem public_row (ps d x) : x ∈ (emit ps d).values ↔
    (∃ p ∈ members ps d, x ∈ p.active) ∧ x.protection = .world := by
  simp [interface,surface,Entry.visible]

theorem reserve (ps d n) : n ∈ (emit ps d).reserved ↔
    ∃ x, ((∃ p ∈ members ps d, x ∈ p.possible) ∧ x.protection = .world) ∧ x.name = n := by
  simp [interface,surface,names,Entry.visible,List.mem_eraseDups]

theorem covers (c r fs d x) (h : x ∈ (emit (load c r fs) d).values) :
    x.name ∈ (emit (load c r fs) d).reserved := by
  obtain ⟨⟨p,hp,hx⟩,pub⟩ := (public_row ..).mp h
  have m := (List.mem_filter.mp hp).1
  exact (reserve ..).mpr ⟨x,⟨⟨p,hp,accounted m hx⟩,pub⟩,rfl⟩

theorem no_reexport (ps d n) (h : ∀ p ∈ members ps d, n ∉ names p.active) :
    n ∉ names (emit ps d).values := by
  intro mem
  obtain ⟨x,m,rfl⟩ := List.mem_map.mp mem
  obtain ⟨⟨p,hp,hx⟩,_⟩ := (public_row ..).mp m
  exact h p hp (List.mem_map.mpr ⟨x,hx,rfl⟩)

def siblings (ps : List Packet) (u : Packet) :=
  (((members ps u.dir).filter (fun p => p.id != u.id)).flatMap Packet.active).filter Entry.shared

theorem isolation (ps u) (x : Entry) (privateFile : x.protection = Privacy.fileOnly) :
    x ∉ siblings ps u := by
  intro h
  have v := (List.mem_filter.mp h).2
  simp [Entry.shared,privateFile] at v

def opened (s : Interface) : Opened → List Entry
  | .qualified => []
  | .names ns => s.values.filter (fun x => ns.contains x.name)
  | .wildcard => s.values

def claims (s : Interface) : Opened → List String
  | .qualified => []
  | .names ns => ns
  | .wildcard => s.reserved

def existsAll (s : Interface) : Opened → Bool
  | .names ns => ns.all (names s.values).contains
  | _ => true

theorem explicit (s ns) : existsAll s (.names ns) ↔
    ∀ n ∈ ns, ∃ x ∈ s.values, x.name = n := by
  simp [existsAll,names]

theorem access {s : Interface} {o x} (h : x ∈ opened s o) : x ∈ s.values := by
  cases o with
  | qualified => contradiction
  | names => exact (List.mem_filter.mp h).1
  | wildcard => exact h

theorem live_storage {s : Interface} {xs : List String} {x} (h : x ∈ s.values) (m : x.name ∈ xs) :
    x ∈ opened s (.names xs) ∧ x ∈ opened s .wildcard := by
  exact ⟨List.mem_filter.mpr ⟨h,by simpa using m⟩,h⟩

end ThorProjectScope
