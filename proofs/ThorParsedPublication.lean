import ThorParsedSpans

/- A project determines one ordered manifest. No caller chooses files,
   specialization keys, positions, origin labels or unchecked suffixes. -/
namespace ThorParsedPublication
open ThorFrontDiscovery (Entry Image)
open ThorOccurrenceProject (project)
open ThorParsedSpans (Tape bytes indices splice Covers)
open ThorParsedLink (Session session link)
open ThorInput (Bytes Edit applyEdits)
open ThorTyped (Key)
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1000

abbrev Slot := ThorParsedIndex.Unit
abbrev Page := String × String × Tape
abbrev Pages := List Page
abbrev Manifest := List Key × Pages

def output (p : Page) : Entry := ⟨p.1,p.2.1,bytes p.2.2⟩
def dest (s : String) :=
  if s.endsWith ".thor" then (s.dropEnd 5).toString ++ ".odin" else s

def edits : Slot → Option (List Edit)
  | (_,_,.inactive) => some []
  | (_,_,.parsed f) => some (f.packet.1.edits.map fun (a,b,str) => ⟨a,b,ThorFrontResolve.spelling str⟩)
  | _ => none

def page (x : Slot) : Option Page := do
  let src := x.2.1
  let es ← edits x
  let tape ← splice x.1 src.raw 0 0 es
  return (src.dir,dest src.name,tape)

theorem accounts {x p} (ok : page x = some p) :
    p.1 = x.2.1.dir ∧ p.2.1 = dest x.2.1.name ∧
    indices p.2.2 = List.range' 0 p.2.2.length ∧
    Covers x.1 0 x.2.1.raw.length p.2.2 ∧
    ∃ es, edits x = some es ∧ applyEdits x.2.1.raw 0 es = some (output p).raw := by
  simp only [page,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨es,plan,t,h,v⟩ := ok
  cases v
  obtain ⟨a,b,c⟩ := ThorParsedSpans.span h
  rw [Nat.zero_add] at c
  exact ⟨rfl,rfl,b,c,es,plan,a⟩

def distinct (ps : Pages) := decide (ps.map (Entry.key ∘ output)).Nodup

def emit (s : Session) : Option Manifest := do
  let ds ← link s
  let ps ← (project s.world.catalog).mapM page
  guard (distinct ps)
  return (ds.map Prod.fst,ps)

def physical (cfg : Image) (ps : Pages) : Image := {cfg with disk := ps.map output,overlay := []}

def matched (s : Session) (m : Manifest) : Bool := decide (emit s = some m)

theorem only {s m n} (left : matched s m) (right : matched s n) : m = n :=
  Option.some.inj ((of_decide_eq_true left).symm.trans (of_decide_eq_true right))

theorem positions {xs ps} (built : List.mapM page xs = some ps) :
    xs.length = ps.length ∧ ∀ (i : Nat) x, xs[i]? = some x →
      ∃ p, ps[i]? = some p ∧ page x = some p := by
  induction xs generalizing ps with
  | nil => simp at built; simp [built]
  | cons a xs ih =>
    simp only [List.mapM_cons,bind,Option.bind_eq_some_iff] at built
    obtain ⟨p,h,tail,t,v⟩ := built
    cases v
    obtain ⟨len,all⟩ := ih t
    refine ⟨by simp [len],?_⟩
    rintro (_|i) x m
    · simp at m
      exact ⟨p,rfl,m ▸ h⟩
    exact all i x m

theorem required {s m} (ok : emit s = some m) (cfg) :
    m.1 = s.entries.map (ThorParsedTypes.key s.entries ∘ Prod.fst) ∧
    (m.2.map (Entry.key ∘ output)).Nodup ∧
    (ThorFrontDiscovery.files (physical cfg m.2)) = m.2.map output ∧
    (project s.world.catalog).length = m.2.length ∧
    ∀ (i : Nat) x, (project s.world.catalog)[i]? = some x →
      ∃ p, m.2[i]? = some p ∧ page x = some p ∧
        indices p.2.2 = List.range' 0 p.2.2.length ∧
        Covers x.1 0 x.2.1.raw.length p.2.2 := by
  simp only [emit,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨ds,l,ps,h,_,g,r⟩ := ok
  cases r
  obtain ⟨len,all⟩ := positions h
  refine ⟨(ThorParsedLink.rows l).1,by simpa [guard,distinct] using g,
    by simp [physical,ThorFrontDiscovery.files],len,?_⟩
  intro i x hit
  obtain ⟨p,m,a⟩ := all i x hit
  exact ⟨p,m,a,(accounts a).2.2.1,(accounts a).2.2.2.1⟩

def publish (img root flags fuel limit o h) :=
  session true img root flags fuel limit o h >>= emit

theorem reproducible (img root flags fuel limit o h) :
    publish img root flags fuel limit o h =
      session false img root flags fuel limit o ThorParsedHost.cold >>= emit := by
  rw [publish,ThorParsedLink.replay]
end ThorParsedPublication
