import ThorProjectScope

/- File-local selection and qualification. The unqualified source searches
   lexical binders, this file, the package and then imports. The target
   expands aliases into entries and looks up slots by spelling. -/
namespace ThorProjectBindings
open ThorProjectUnits ThorProjectPaths ThorProjectScope
open ThorLocalTyping (Scope Symbol)
set_option maxHeartbeats 2000000

structure Use where
  qualifier : Option String
  name : String
  deriving DecidableEq

def imports (api : Dir → Interface) (u : Packet) :=
  u.imports.flatMap fun i => opened (api i.dest) i.opened

def reserved (api : Dir → Interface) (u : Packet) :=
  u.imports.flatMap fun i => claims (api i.dest) i.opened

def namespaces (u : Packet) := u.imports.filterMap Edge.qualifier

-- Explicit choices are checked even when unused. A potential wildcard
-- export only occupies a slot, it need not be active in this build.
def check (api : Dir → Interface) (u : Packet) :=
  u.imports.all (fun i => existsAll (api i.dest) i.opened) &&
  decide (namespaces u).Nodup &&
  decide (names u.active ++ reserved api u).Nodup

theorem selected {api u} (h : check api u) {i} (mem : i ∈ u.imports)
    {ns} (e : i.opened = .names ns) {n} (m : n ∈ ns) :
    ∃ x ∈ (api i.dest).values, x.name = n := by
  simp only [check,Bool.and_eq_true,List.all_eq_true] at h
  have a := h.1.1 i mem
  rw [e,explicit] at a
  exact a n m

theorem conflict {api u} (h : check api u) :
    (reserved api u).Nodup ∧ ∀ n ∈ names u.active, n ∉ reserved api u := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  have ok := h.2
  rw [List.nodup_append] at ok
  exact ⟨ok.2.1,fun n hn hm => ok.2.2 n hn n hm rfl⟩

theorem public_import {ps u x} (h : x ∈ imports (emit ps) u) :
    ∃ i ∈ u.imports, (∃ p ∈ members ps i.dest, x ∈ p.active) ∧ x.protection = .world := by
  obtain ⟨i,m,o⟩ := List.mem_flatMap.mp h
  exact ⟨i,m,(public_row ..).mp (access o)⟩

def symbol (x : Entry) : Symbol := (x.site,x.decl.meaning)
def bindings (xs : List Entry) := xs.map fun x => (x.name,symbol x)
def catalog (xs : List Entry) : ThorElabCall.Catalog :=
  xs.map fun x => (ThorCompositionPilot.key x.site,x.decl.templates)

-- Source rule for a single edge, applied before searching the next edge.
def candidates (api : Dir → Interface) (q : Option String) (i : Edge) :=
  match q with
  | none => opened (api i.dest) i.opened
  | some n => if i.qualifier = some n then (api i.dest).values else []

def entries (ps : List Packet) (u : Packet) (q : Option String) :=
  let localRows := if q.isNone then u.active ++ siblings ps u else []
  localRows ++ u.imports.flatMap (candidates (surface ps) q)

-- The target records namespace entries separately, including the
-- namespace of a selective import. Blank imports have no such entry.
def aliases (api : Dir → Interface) (is : List Edge) :=
  is.filterMap fun i => i.qualifier.map fun n => (n,(api i.dest).values)

def indexed (ps : List Packet) (u : Packet) : Option String → List Entry
  | none => u.active ++ siblings ps u ++ imports (emit ps) u
  | some n => (aliases (emit ps) u.imports).flatMap fun a =>
      if a.1 = n then a.2 else []

theorem qualified (api is n) :
    ((aliases api is).flatMap fun a => if a.1 = n then a.2 else []) =
      is.flatMap (candidates api (some n)) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    unfold aliases at *
    cases h : i.qualifier <;> simp [candidates,h,ih]

theorem table (ps u q) : indexed ps u q = entries ps u q := by
  cases q with
  | none => simp [indexed,interface,entries,imports]; rfl
  | some n => simp [indexed,qualified,entries,interface]

def contextOf (u : Packet) (ls : List Entry) (q : Option String) (rows : List Entry) : Scope :=
  ⟨⟨u.id,0⟩,bindings rows,if q.isNone then bindings ls else []⟩

def plain (ls : List Entry) (u : Packet) (q : Use) :=
  match q.qualifier with
  | none => true
  | some n => !(names ls).contains n && (namespaces u).contains n

def lookup (ps u ls q) := if plain ls u q then
    ThorLocalTyping.resolve (contextOf u ls q.qualifier (entries ps u q.qualifier)) q.name
  else none

def fetch (ps u ls q) := if plain ls u q then
    ThorElabTypes.lexical (contextOf u ls q.qualifier (indexed ps u q.qualifier)) q.name
  else none

theorem binding (ps u ls q) : fetch ps u ls q = lookup ps u ls q := by
  simp only [fetch,lookup,table,ThorElabTypes.lexical,ThorElabTypes.nearest,ThorLocalTyping.resolve]

theorem shadow (ps u x ls) :
    fetch ps u (x::ls) ⟨none,x.name⟩ = some (symbol x) := by
  simp [binding,lookup,plain,ThorLocalTyping.resolve,ThorLocalTyping.visible,contextOf,bindings]

theorem masked (ps u x ls n) :
    fetch ps u (x::ls) ⟨some x.name,n⟩ = none := by
  simp [fetch,plain,names]

end ThorProjectBindings
