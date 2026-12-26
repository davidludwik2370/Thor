import P3Imports

/- Syntax is a relation on the caller's world. There is no production
   driver, supplied file list, certificate or fixed amount of fuel here.
   A project with a missing parse has no positive derivation. This is a
   proof obligation on valid requests, never a criterion for validity. -/
namespace Production.Syntax
open PartC (Input Platform)
open Physical (Walk Walked Request initial advance effective)
open ThorFrontDiscovery (Entry Image)
open ThorFrontParse (Packet)
open ThorShipReads (run World)
set_option autoImplicit false

abbrev Trees := List (Entry × Packet)

def file (img : Image) (e : Entry) : Option (Option (Entry × Packet)) := do
  let some u ← Frontend.select img e | return none
  return some (e,← Frontend.packet u false)

def trees (img : Image) : List Entry → Option Trees
  | [] => some []
  | e::es => do
    let one ← file img e
    let tail ← trees img es
    return one.toList ++ tail

theorem atFile {img e p} (hit : file img e = some (some p)) :
    p.1 = e ∧ ∃ u, Frontend.select img e = some (some u) ∧
      Frontend.packet u false = some p.2 := by
  simp only [file,bind,Option.bind_eq_some_iff] at hit
  obtain ⟨_|u,h,k⟩ := hit
  · cases k
  · simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at k
    obtain ⟨_,r,rfl⟩ := k
    exact ⟨rfl,u,h,r⟩

theorem members {img es ts} (ok : trees img es = some ts) (p : Entry × Packet) :
    p ∈ ts ↔ p.1 ∈ es ∧ file img p.1 = some (some p) := by
  induction es generalizing ts with
  | nil => cases ok; simp
  | cons e es ih =>
    simp only [trees,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨one,read,tail,parsed,rfl⟩ := ok
    rw [List.mem_append,ih parsed,List.mem_cons]
    have head : p ∈ one.toList ↔ p.1 = e ∧ file img p.1 = some (some p) := by
      cases one with
      | none => simp; rintro eq; rw [eq,read]; simp
      | some f =>
        simp only [Option.toList_some,List.mem_singleton]
        constructor
        · rintro rfl
          exact ⟨(atFile read).1,by rw [(atFile read).1,read]⟩
        · rintro ⟨eq,h⟩
          rw [eq,read] at h
          cases h; rfl
    rw [head,or_and_right]

theorem noMissing {img es ts e} (ok : trees img es = some ts) (mem : e ∈ es) :
    ∃ v, file img e = some v := by
  induction es generalizing ts with
  | nil => contradiction
  | cons f es ih =>
    simp only [trees,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨v,seen,tail,rest,_⟩ := ok
    rcases List.mem_cons.mp mem with rfl|later
    · exact ⟨v,seen⟩
    · exact ih rest later

theorem unfinished {img es e u} (mem : e ∈ es)
    (active : Frontend.select img e = some (some u)) (bad : Frontend.packet u false = none) :
    trees img es = none := by
  cases parsed : trees img es with
  | none => rfl
  | some ts =>
    obtain ⟨_,ok⟩ := noMissing parsed mem
    simp [file,active,bad] at ok

-- Reconstruct a walk of arbitrary finite length, with the state fixed
-- after exhaustion. Any two finished traversals must be identical.
def prefixAt (w : World) (follow : Physical.Imports) (root : Request) : Nat → Option Walk
  | 0 => some (initial root)
  | n+1 => do
    let q ← prefixAt w follow root n
    if q.pending = [] then return q else run w (advance follow q)

theorem finite {w follow root q} (h : Walked w follow root q) :
    ∃ n, prefixAt w follow root n = some q := by
  induction h with
  | start => exact ⟨0,rfl⟩
  | more _ pending next ih =>
    obtain ⟨n,got⟩ := ih
    exact ⟨n+1,by simp [prefixAt,got,pending,next]⟩

theorem retains {w follow root q n} (h : prefixAt w follow root n = some q)
    (end' : q.pending = []) (k : Nat) : prefixAt w follow root (n+k) = some q := by
  induction k with
  | zero => exact h
  | succ k ih => simp [prefixAt,ih,end']

theorem oneWalk {w follow root q r} (left : Walked w follow root q)
    (endL : q.pending = []) (right : Walked w follow root r) (endR : r.pending = []) : q = r := by
  obtain ⟨i,l⟩ := finite left
  obtain ⟨j,r'⟩ := finite right
  have a := retains l endL j
  have b := retains r' endR i
  rw [Nat.add_comm] at b
  exact Option.some.inj (a.symm.trans b)

def config (p : Platform) (x : Input) (src : Origins.Prepared) : Option Image :=
  Imports.setup ⟨src.command.action,p.host,src.command.flagsForSelection,
    (src.settings p).collections,x.overlays⟩

def Project (p : Platform) (x : Input) (ts : Trees) :=
  ∃ src img q, run (effective x) (Origins.prepare p (Origins.request x)) = some src ∧
    config p x src = some img ∧
    Walked (effective x) (Imports.queue (Imports.library p src.root) img) src.root q ∧ q.pending = [] ∧
    trees { img with disk := q.sources } q.sources = some ts

theorem unique {p x ts us} (a : Project p x ts) (b : Project p x us) : ts = us := by
  obtain ⟨s,i,q,prep,opts,walk,end',done⟩ := a
  obtain ⟨t,j,r,prep',opts',walk',end'',done'⟩ := b
  rw [prep] at prep'
  cases prep'
  rw [opts] at opts'
  cases opts'
  cases oneWalk walk end' walk' end''
  exact Option.some.inj (done.symm.trans done')

end Production.Syntax
