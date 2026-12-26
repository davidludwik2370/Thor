import P3Inventory
import P3Bindings

/- The front pass keeps the exact input snapshot across every step. The
   resolver can supply bindings and type information. It cannot supply
   the selected files, the scanner output or a different syntax tree. -/
namespace Production.Inspection
open PartC
open ThorFrontDiscovery (Entry)
open ThorFrontParse (Packet)
set_option autoImplicit false

structure Facts where
  active : List Site
  bindings : List Binding
  graph : List (Binding × List Binding)
  layouts : List Layout

structure InputView where
  source : Snapshot
  trees : Option Syntax.Trees

-- Preserve absent or malformed packets as a separate state. A diagnostic
-- can still be delivered. Missing packets alone never authorize one.
def read (s : Snapshot) : Option Syntax.Trees := do
  let ts ← Syntax.trees s.image s.image.disk
  guard (ts.map (fun pair => pair.1.key)).Nodup
  guard (ts.all fun (e,p) => ThorFrontResolve.valid e.raw (ThorFrontResolve.rows p.input))
  return ts

def prepare (s : Snapshot) : InputView := ⟨s,read s⟩

-- Each unconditional lexical write must occur in the binder output.
-- Multiple specializations may use the same span. Every one must name
-- the same exact binder slot. Do not patch or synthesize the evidence.
def matching (bs : List Binding) (w : Locals.Write) : Bool :=
  bs.any (fun b => b.useSite == w.occurrence) &&
  bs.all (fun b => decide (b.useSite = w.occurrence → b.declaration = w.slot))

theorem matching_iff (bs w) : matching bs w = true ↔ Locals.agrees bs w := by
  simp only [matching,Locals.agrees,Bool.and_eq_true,List.any_eq_true,List.all_eq_true,
    beq_iff_eq,decide_eq_true_eq]

def aligned (ts : Syntax.Trees) (bs : List Binding) : Bool :=
  match Locals.pages ts with
  | none => false
  | some ps => ps.all fun s => (Locals.writes s).all (matching bs)

theorem aligned_iff (t : Typed) :
    aligned t.packets t.bindings = true ↔ Locals.Recorded t := by
  unfold Locals.Recorded aligned
  cases Locals.pages t.packets <;> simp [matching_iff]

def output (v : InputView) (d : Facts) (ts : Syntax.Trees) : Typed :=
  ⟨v.source,ts,d.active,d.bindings,d.graph,d.layouts⟩

def assemble (v : InputView) (d : Facts) : Option Typed := do
  let ts ← v.trees
  guard (aligned ts d.bindings)
  return output v d ts

theorem assembled {v d t} : assemble v d = some t ↔
    (∃ ts, v.trees = some ts ∧ output v d ts = t) ∧ Locals.Recorded t := by
  rw [← aligned_iff]
  cases h : v.trees with
  | none => simp [assemble,h]
  | some ts =>
    cases ok : aligned ts d.bindings <;> simp [assemble,h,ok,guard,show (failure : Option Unit) = none from rfl]
    · intro eq
      subst t
      exact ok
    · intro eq
      subst t
      exact ok

-- Prove classification from the actual file selector. In particular a
-- scan failure does not become a successful inactive file.
theorem disabled {s : Snapshot} {e : Entry} (h : Syntax.file s.image e = some none) :
    Inventory.active s e = some false := by
  cases named : listedName (ThorC1ScanBoundary.Physical.config s.image) e with
  | false => simp [Inventory.active,choose,named]
  | true =>
    cases seen : ThorC1ScanBoundary.Prologue.read
        (ThorC1ScanBoundary.Physical.config s.image) s.image.testing e.raw with
    | none => simp [Syntax.file,Frontend.select,named,seen] at h
    | some pair =>
      obtain ⟨events,tags⟩ := pair
      cases a : tags.active with
      | false => simp [Inventory.active,choose,named,seen,a]
      | true =>
        simp [Syntax.file,Frontend.select,named,seen,a,Option.bind_eq_some_iff] at h
        obtain ⟨_,⟨_,_,rfl⟩,bad⟩ := h
        simp [Option.bind_eq_some_iff] at bad

theorem enabled {s : Snapshot} {e : Entry} {p : Entry × Packet}
    (hit : Syntax.file s.image e = some (some p)) :
    Inventory.active s e = some true := by
  obtain ⟨_,_,sel,_⟩ := Syntax.atFile hit
  exact (Frontend.original sel).2.1

theorem order (s : Snapshot) {es ts} (ok : Syntax.trees s.image es = some ts) :
    ts.map Prod.fst = es.filter (fun e => Inventory.active s e == some true) := by
  induction es generalizing ts with
  | nil => cases ok; rfl
  | cons e es ih =>
    simp only [Syntax.trees,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨one,hit,tail,rest,rfl⟩ := ok
    cases one with
    | none => simp [disabled (s := s) hit,ih rest]
    | some item => simp [enabled (s := s) hit,(Syntax.atFile hit).1,ih rest]

theorem exactInput {s d t} (built : assemble (prepare s) d = some t) :
    Inventory.Packets s t := by
  obtain ⟨⟨ts,hit,rfl⟩,_⟩ := assembled.mp built
  change read s = some ts at hit
  simp [read,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨_,got,unique,valid,rfl⟩ := hit
  refine ⟨rfl,?_,order s got,unique,?_,got⟩
  · intro e mem
    obtain ⟨_|pair,h⟩ := Syntax.noMissing got mem
    · exact ⟨false,disabled h⟩
    · exact ⟨true,enabled h⟩
  · intro e p mem
    exact valid _ _ mem

-- Invalid inputs may receive the resolver's original refusal, or be
-- deferred to a later check. Successfully emitting a typed project
-- without an independent parse is a failure of the model, never evidence
-- that the program itself was rejected.
def conclude (v : InputView) : Answer Facts → Answer Typed
  | .done f =>
    match assemble v f with
    | some t => .done t
    | none => .failed "incomplete selection or inconsistent lexical write bindings"
  | .refused ds => .refused ds
  | .failed why => .failed why
  | .diverged => .diverged

abbrev Binder := Machine InputView Facts Front

def resolve (m : Binder) : Machine Snapshot Typed Front where
  State := InputView × m.State
  enter a s := let v := prepare s; (v,m.enter a v)
  kind q := m.kind q.2
  step a q := match m.step a q.2 with
    | .next k => .next (q.1,k)
    | .halt y => .halt (conclude q.1 y)

theorem forward {m : Binder} {a q y} (v : InputView) (ran : Runs m a q y) :
    Runs (resolve m) a (v,q) (conclude v y) := by
  induction ran with
  | halt stop => exact .halt (by simp [resolve,stop])
  | next step _ ih => exact .next (by simp [resolve,step]) ih

theorem reflectRun {m : Binder} {a q y} (ran : Runs (resolve m) a q y) :
    ∃ z, Runs m a q.2 z ∧ conclude q.1 z = y := by
  induction ran with
  | halt stop =>
    simp only [resolve] at stop
    split at stop <;> cases stop
    exact ⟨_,.halt (by assumption),rfl⟩
  | next step _ ih =>
    simp only [resolve] at step
    split at step <;> cases step
    obtain ⟨z,h,yes⟩ := ih
    exact ⟨_,.next (by assumption) h,yes⟩

theorem sameOutcome (m : Binder) (a : Attempt) (s : Snapshot) :
    execute (resolve m) a s = conclude (prepare s) (execute m a (prepare s)) := by
  by_cases halts : ∃ y, Runs m a (m.enter a (prepare s)) y
  · obtain ⟨y,ran⟩ := halts
    rw [reached ran]
    exact reached (forward _ ran)
  · have no : ¬ ∃ y, Runs (resolve m) a ((resolve m).enter a s) y := by
      rintro ⟨_,h⟩
      obtain ⟨_,ran,_⟩ := reflectRun h
      exact halts ⟨_,ran⟩
    unfold execute
    rw [dite_eq_right no,dite_eq_right halts]
    rfl

theorem outputIff {m a s t} :
    execute (resolve m) a s = .done t ↔
      ∃ d, execute m a (prepare s) = .done d ∧ assemble (prepare s) d = some t := by
  rw [sameOutcome]
  cases execute m a (prepare s) with
  | done d => cases h : assemble (prepare s) d <;> simp [conclude,h]
  | refused | failed | diverged => simp [conclude]

theorem packets {m a s t} (ok : execute (resolve m) a s = .done t) :
    Inventory.Packets s t := by
  obtain ⟨_,_,made⟩ := outputIff.mp ok
  exact exactInput made

theorem recorded {m a s t} (ok : execute (resolve m) a s = .done t) :
    Locals.Recorded t := by
  obtain ⟨_,_,made⟩ := outputIff.mp ok
  exact (assembled.mp made).2

theorem forced {m a t n b u s}
    (first : execute (resolve m) a s = .done t)
    (second : execute (resolve n) b s = .done u) :
    t.snapshot = u.snapshot ∧ t.packets = u.packets :=
  ⟨(packets first).snapshot.trans (packets second).snapshot.symm,
    Option.some.inj ((packets first).parsed.symm.trans (packets second).parsed)⟩

end Production.Inspection
