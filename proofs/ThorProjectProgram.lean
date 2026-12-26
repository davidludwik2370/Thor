import ThorProjectLink
import ThorHelperProgram

/- A request contributes its written arguments and caller state. It
   cannot supply the spelling, scope, origin or overload set used here.
   Those are rebuilt from the reachable project and lexical locals. -/
namespace ThorProjectProgram
open ThorProjectUnits ThorProjectPaths ThorProjectLink ThorProjectBindings
open ThorElabProgram (Request)
open ThorStageProgram (Input Image Legal)
open ThorStageCache (Key)
set_option maxHeartbeats 4000000

structure Workspace where
  config : ThorProjectConfig.Config
  roots : Roots
  files : List File
  root : Dir

structure Site where
  unit : Packet
  locals : List Entry
  use : Use

def rows (native : Bool) (ps : List Packet) (s : Site) :=
  if native then indexed ps s.unit s.use.qualifier else entries ps s.unit s.use.qualifier

def allRows (native ps) (s : Site) :=
  (if s.use.qualifier.isNone then s.locals else []) ++ rows native ps s

def request (native : Bool) (ps : List Packet) (s : Site) (q : Request) : Request :=
  { q with scope := contextOf s.unit s.locals s.use.qualifier (rows native ps s),
           name := s.use.name, catalog := catalog (allRows native ps s),
           site := {q.site with file := s.unit.id} }

theorem binding (ps s q) : request true ps s q = request false ps s q := by
  simp [request,allRows,rows,table]

def atSite (native ps s) (i : Input) := {i with request := request native ps s i.request}

def reference (w : Workspace) := read w.config w.roots w.files
def manifest (w : Workspace) := live (reference w) w.root

def Available (w : Workspace) (s : Site) :=
  Valid (reference w) w.root ∧ s.unit ∈ manifest w ∧ plain s.locals s.unit s.use

def resolve (w : Workspace) (s : Site) (i : Input) : Option Input := do
  let ps ← project w.config w.roots w.files w.root
  guard (ps.contains s.unit && plain s.locals s.unit s.use)
  return atSite true ps s i

theorem resolution (w s i v) : resolve w s i = some v ↔
    Available w s ∧ atSite false (manifest w) s i = v := by
  simp only [resolve,bind,Option.bind_eq_some_iff,decision,Available,manifest,reference]
  simp [atSite,binding,and_assoc,guard]

def build (w s i) (k : Key) := (resolve w s i).bind fun v => ThorStageProgram.checked v k

theorem admission (w s i k p) : build w s i k = some p ↔
    Available w s ∧ Legal (atSite false (manifest w) s i) k p := by
  simp [build,Option.bind_eq_some_iff,resolution,ThorStageProgram.admission,and_assoc]

theorem composition {w s i k p} (h : build w s i k = some p) :
    let v := atSite false (manifest w) s i
    ThorStageProgram.target v = .ok (some p) ∧
    ThorStageProgram.trace true v p = ThorStageProgram.trace false v p ∧
    ThorInvokeHistory.Stable (ThorStageProgram.trace true v p) :=
  ThorStageProgram.histories ((admission ..).mp h).2

def operand {w s i k p} (h : build w s i k = some p) : ThorHelperProgram.Operand :=
  ⟨atSite false (manifest w) s i,k,p,((admission ..).mp h).2⟩

theorem field {w s i k p} (h : build w s i k = some p)
    (f : ThorHelperFormat.Hole ThorCompositionPilot.World ThorExpressions.Pack V) :
    ThorHelperFormat.run (ThorHelperFormat.emit (.field
      {f with value := ThorHelperProgram.operand true (operand h)})) =
    ThorHelperFormat.spec (.field {f with value := ThorHelperProgram.operand false (operand h)}) :=
  ThorHelperProgram.field _ _

-- The declaration that supplies a chosen template is the one selected
-- by lexical lookup, even when imports repeat a target under two aliases.
def choose (native ps s q) :=
  let r := request native ps s q
  ThorElabCall.select native r.scope r.catalog r.name r.explicit r.actuals

theorem overload (ps s q) : choose true ps s q = choose false ps s q := by
  simp only [choose,binding,ThorElabCall.selected]

theorem provider {ps s q c} (h : choose true ps s q = some c) :
    ∃ ds, ThorElabCall.lookup false (request false ps s q).scope
      (catalog (allRows false ps s)) s.use.name = some ds ∧
      c.decl ∈ ds ∧ ThorElabRank.Applicable q.explicit q.actuals c.decl c ∧ c.decl.enabled := by
  unfold choose at h
  simp only [binding] at h
  exact ThorElabCall.linked h


def byId (w : Workspace) (id : Nat) (ls : List Entry) (q : Use) (i : Input) : Option Input := do
  let ps ← project w.config w.roots w.files w.root
  let u ← unitAt ps id
  guard (plain ls u q)
  return atSite true ps ⟨u,ls,q⟩ i

theorem discovery (w id ls q i v) :
    byId w id ls q i = some v ↔
    ∃ u : Packet, u.id = id ∧ resolve w ⟨u,ls,q⟩ i = some v := by
  cases h : project w.config w.roots w.files w.root with
  | none => simp [byId,resolve,h]
  | some ps =>
    obtain ⟨ok,rfl⟩ := (decision ..).mp h
    simp only [byId,resolve,h,Option.bind_some,bind,Option.bind_eq_some_iff]
    constructor
    · rintro ⟨u,hu,r⟩
      refine ⟨u,eq_of_beq (List.find?_some (p := fun a : Packet => a.id == id) hu),?_⟩
      have m := List.mem_of_find?_eq_some hu
      simpa [m] using r
    · rintro ⟨u,rfl,f⟩
      have m : u ∈ live (read w.config w.roots w.files) w.root := by
        apply Classical.byContradiction
        intro miss
        simp [guard,miss] at f
      exact ⟨u,(identified ok.1 u).mpr m,by simpa [m] using f⟩

-- A successful overload decision has a real defining entry in the
-- visible list. The catalog is built from those entries alone.
theorem origin {ps s q c} (h : choose true ps s q = some c) :
    ∃ x ∈ allRows false ps s, c.decl ∈ x.decl.templates := by
  obtain ⟨ds,hit,m,_⟩ := provider h
  unfold ThorElabCall.lookup at hit
  simp only [Bool.false_eq_true,↓reduceIte,bind,Option.bind_eq_some_iff] at hit
  obtain ⟨_,_,hit⟩ := hit
  split at hit
  · obtain ⟨as,bs,e,_⟩ := List.lookup_eq_some_iff.mp hit
    have found : ∃ k, (k,ds) ∈ catalog (allRows false ps s) := by
      rw [e]
      exact ⟨_,List.mem_append.mpr (.inr List.mem_cons_self)⟩
    obtain ⟨_,found⟩ := found
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp found
    have t := (Prod.mk.inj eq).2
    exact ⟨x,hx,t.symm ▸ m⟩
  · contradiction

-- Only helpers actually demanded before a stop need project builds.
abbrev Jobs := Key → Site × Input
def env (w : Workspace) (jobs : Jobs) (k : Key) :=
  atSite false (manifest w) (jobs k).1 (jobs k).2

open ThorStageSchedule (Ready Index Task step proceed schedule spec)
open ThorStagePlan (demand discover)
open ThorStageProgram (evaluate)

def Prepared (w : Workspace) (jobs : Jobs) (ready : Ready) : List Task → Prop
  | [] => True
  | j::js =>
    let k := ThorStageSchedule.key j
    (ThorStageExecute.choose k.options j.facts (ready k) = .start →
      ∃ p, build w (jobs k).1 (jobs k).2 k = some p) ∧
    (proceed (step (evaluate false (env w jobs)) ready j) → Prepared w jobs ready js)

theorem covers {w jobs ready js} (ok : Prepared w jobs ready js) :
    ThorStageProgram.Covered (env w jobs) ready js := by
  induction js with
  | nil => trivial
  | cons j js ih =>
    simp only [Prepared] at ok
    constructor
    · intro launch
      obtain ⟨p,h⟩ := ok.1 launch
      exact ⟨p,((admission ..).mp h).2⟩
    · exact fun h => ih (ok.2 h)

theorem replay {w jobs ready p db} (ok : Prepared w jobs ready (demand p))
    (inv : ThorStageCache.Sound (evaluate true (env w jobs)) db) (enabled : Bool) (index : Index) :
    schedule (evaluate true (env w jobs)) ready enabled index db (discover p false []) =
      spec (evaluate false (env w jobs)) ready (demand p) :=
  ThorStageProgram.composition (covers ok) inv enabled index

end ThorProjectProgram
