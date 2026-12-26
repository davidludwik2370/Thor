import P3Schedule
import P3Query
import P3Missing
import P3RowRoute
import P3Allocation

namespace Production.Standard.Packages
open PartC Calls
open ThorShipReads (World)
set_option autoImplicit false

-- Check packages in dependency order. One pass must remove at least
-- one remaining directory. A cyclic package graph cannot silently be
-- treated as ordinary mutually recursive procedures.
def ordered (arcs : List (String × String)) : Nat → List String → Bool
  | _,[] => true
  | 0,_ :: _ => false
  | n+1,left =>
    let waiting := left.filter fun dir =>
      arcs.any fun (src,dst) => src == dir && left.contains dst
    waiting.length < left.length && ordered arcs n waiting

structure Program where
  modules : List String
  code : Calls.Package
  layouts : List Layout
  reflection : List (String × String)

def Program.runtime (program : Program) : Flow.Runtime :=
  let r := Calls.run program.code
  {r with abi := {r.abi with modules := program.modules, types := program.layouts, reflection := program.reflection}}

def Program.prepared (program : Program) (fs : Calls.Package) : Flow.Runtime :=
  let r := Calls.Mapping.runtime fs
  {r with abi := {r.abi with modules := program.modules, types := program.layouts, reflection := program.reflection}}

theorem Program.serial {program : Program} {fs : Calls.Package} (h : Calls.Mapping.enabled fs = false) :
    program.prepared fs = Program.runtime {program with code := fs} := by
  unfold Program.prepared
  rw [Calls.Mapping.serial h]
  rfl

def Program.plan (program : Program) : Flow.Plan :=
  match program.code.flatMap (fun f => f.2.errors) with
  | [] => Stage.plan program.prepared (Stage.schedule program.code)
  | first::rest => .reject first rest

theorem Program.staged {program : Program} {steps witness}
    (clean : program.code.flatMap (fun f => f.2.errors) = [])
    (ok : Stage.replay steps (Stage.schedule program.code) = some witness) (w) :
    Flow.resolve w [] program.plan =
      some (.valid (Flow.runtime (program.prepared witness.code) witness.events)) := by
  simp only [Program.plan,clean,Stage.delivers ok,List.nil_append]

def link (c : Context) (entry : String) (files : List ThorFrontDiscovery.Entry)
    (paths : Paths) : Option Program := do
  let pages ← files.mapM (page c)
  let dirs := (pages.map Page.dir).eraseDups
  let units ← dirs.mapM fun dir => do
    let some front := pages.find? (fun p => p.dir == dir) | none
    guard ((front.name == "main") == (dir == entry))
    guard (pages.all fun p => p.dir != dir || p.name == front.name)
    pure front.name
  guard units.Nodup
  let edges ← pages.mapM fun s => s.imports.mapM fun edge => do
    let dir ← dest paths edge
    guard (dirs.contains dir)
    pure (s.dir,dir)
  guard (ordered edges.flatten dirs.length dirs)
  guard (pages.all fun s => s.dir == entry || (s.declarations.lookup "main").isNone)
  let linked ← elaborate pages paths
  let permissions ← Calls.Access.checked linked.code
  let authorized ← Contracts.checked pages permissions
  let checked ← Attributes.enforce pages paths linked.types authorized
  let fs := Stage.annotate (Stage.mode c.command) checked
  guard ((fs.lookup "main").isSome && coordinated (fs.flatMap (fun f => f.2.errors)))
  guard (Stage.admitted fs)
  let aliases := linked.types.names.reverse.map fun (k,ty) => (k,ty.native)
  let parameters := linked.templates.flatMap fun (k,r) => (slots r.header).map (k,·)
  return ⟨units,fs,linked.types.shapes.reverse.map Shape.layout,aliases ++ parameters⟩

-- Recover canonical destination identities even for an alias of a
-- directory we have visited already. Never re-infer identity from the
-- text of an import or from an equal pair of files.
def bindings : List Physical.Request → ThorShipReads.Task Paths
  | [] => .done []
  | .single _ _::tail => bindings tail
  | .package path _::tail =>
    .ask (.binding path) fun
      | .resolved dir =>
        ThorShipReads.bind (bindings tail) fun rest => .done ((path,dir)::rest)
      | _ => .fail

def read {α : Type} (k : Option α → Flow.Plan) : ThorShipReads.Task α → Flow.Plan
  | .done a => k (some a)
  | .fail => k none
  | .ask q f => .ask q fun
      | some reply => read k (f reply)
      | none => k none

theorem observed {α : Type} (w : World) (es) (k : Option α → Flow.Plan) (task : ThorShipReads.Task α) :
    Flow.resolve w es (read k task) = Flow.resolve w es (k (ThorShipReads.run w task)) := by
  induction task with
  | done | fail => rfl
  | ask q f ih =>
    rw [read,Flow.resolve,ThorShipReads.run]
    cases hit : w q with
    | none => rfl
    | some reply => exact ih reply

theorem alias {w visits pairs} (found : ThorShipReads.run w (bindings visits) = some pairs)
    (path dir : String) (has : (path,dir) ∈ pairs) :
    w (.binding path) = some (.resolved dir) ∧ ∃ mode, Physical.Request.package path mode ∈ visits := by
  induction visits generalizing pairs with
  | nil => cases found; contradiction
  | cons q rest ih =>
    cases q with
    | single =>
      obtain ⟨ok,m,r⟩ := ih found has
      exact ⟨ok,m,List.mem_cons_of_mem _ r⟩
    | package k m =>
      rw [bindings,ThorShipReads.run] at found
      obtain ⟨result,got,more⟩ := Option.bind_eq_some_iff.mp found
      cases result <;> try contradiction
      rw [ThorShipReads.chain] at more
      obtain ⟨tail,previous,result⟩ := Option.bind_eq_some_iff.mp more
      rw [ThorShipReads.run,Option.some.injEq] at result
      subst pairs
      rcases List.mem_cons.mp has with eq|other
      · cases eq
        exact ⟨got,m,List.mem_cons_self⟩
      · obtain ⟨ok,v,r⟩ := ih previous other
        exact ⟨ok,v,List.mem_cons_of_mem _ r⟩

def linked (c : Context) (entry : String) (q : Physical.Walk) (paths : Option Paths) :
    Option Program := do
  guard q.pending.isEmpty
  link c entry q.sources (← paths)

def finish (c : Context) (entry : String) (fallback : Flow.Plan) : Option Physical.Walk → Flow.Plan
  | none => fallback
  | some q =>
    if q.pending.isEmpty then
      read (fun bs => ((linked c entry q bs).map Program.plan).getD
        (Contracts.Rows.Caller.dispatch c entry q (Query.fallback c q bs fallback))) (bindings q.visited)
    else
      match Missing.source c q.sources with
      | none => fallback
      | some edges => read (fun
        | some (some edge) => .reject (Missing.cause edge) []
        | _ => fallback) (Missing.first edges)

def extend (remaining : Flow.Source) : Flow.Source := fun p i =>
  let c := context p i
  match i.entries.head? with
  | none => remaining p i
  | some e =>
    if admits p i then
      .graph i.root (requests c) (finish c e.dir (remaining p i))
    else remaining p i

-- The numbered computation supplies evidence of the result, never a
-- cutoff. Failed reads, cyclic imports and incomplete analysis all
-- delegate the original request. They cannot drop a source obligation.
def probe (w : World) (p : Platform) (i : Origins.Prepared) (n : Nat) : Option Program := do
  guard (admits p i)
  let e ← i.entries.head?
  let c := context p i
  let q := Discovery.after w (requests c) i.root n
  linked c e.dir q (ThorShipReads.run w (bindings q.visited))

theorem sufficient {w p i n result} (ok : probe w p i n = some result)
    (more : Flow.Source) (es : List Effect) :
    Flow.resolve w es (extend more p i) = Flow.resolve w es result.plan := by
  unfold probe at ok
  by_cases allowed : admits p i = true
  · cases first : i.entries.head? with
    | none => simp [guard,allowed,first] at ok
    | some e =>
      simp only [guard,allowed,↓reduceIte,first,pure,bind,Option.bind_some] at ok
      let c := context p i
      let q := Discovery.after w (requests c) i.root n
      have hit : linked c e.dir q (ThorShipReads.run w (bindings q.visited)) = some result := ok
      have done : q.pending = [] := by
        cases h : q.pending with
        | nil => rfl
        | cons => simp [linked,guard,h] at hit; contradiction
      have fixed : Discovery.discover w (requests c) i.root = some q :=
        Discovery.atDepth (n := n) rfl (.inl done)
      simp only [extend,first,allowed,↓reduceIte,Flow.resolve]
      rw [fixed]
      simp only [finish,done,List.isEmpty_nil,↓reduceIte,observed]
      rw [hit]
      rfl
  · simp [guard,allowed] at ok
    contradiction

-- A row program or diagnostic needs its own proof of dispatch.
-- A failed discovery or a successful earlier linker must never select it.
def rowDecision (w : World) (p : Platform) (i : Origins.Prepared) (n : Nat) : Option Contracts.Rows.Caller.Judgment := do
  guard (admits p i)
  let e ← i.entries.head?
  let c := context p i
  let q := Discovery.after w (requests c) i.root n
  guard (q.pending.isEmpty &&
    (linked c e.dir q (ThorShipReads.run w (bindings q.visited))).isNone)
  Contracts.Rows.Caller.derive c e.dir q

theorem rowSelected {w p i n cause} (ok : rowDecision w p i n = some cause)
    (more : Flow.Source) (es : List Effect) :
    Flow.resolve w es (extend more p i) = Flow.resolve w es cause.plan := by
  unfold rowDecision at ok
  by_cases allowed : admits p i = true
  · cases first : i.entries.head? with
    | none => simp [guard,allowed,first] at ok
    | some e =>
      let c := context p i
      let q := Discovery.after w (requests c) i.root n
      simp only [guard,allowed,↓reduceIte,first,pure,bind,Option.bind_some] at ok
      change (if q.pending.isEmpty &&
        (linked c e.dir q (ThorShipReads.run w (bindings q.visited))).isNone
        then some () else none).bind (fun _ => Contracts.Rows.Caller.derive c e.dir q) = some cause at ok
      split at ok <;> try contradiction
      rename_i ready
      simp only [Bool.and_eq_true,List.isEmpty_iff,Option.isNone_iff_eq_none] at ready
      have hit : Contracts.Rows.Caller.derive c e.dir q = some cause := ok
      have fixed : Discovery.discover w (requests c) i.root = some q :=
        Discovery.atDepth (n := n) rfl (.inl ready.1)
      simp only [extend,first,allowed,↓reduceIte,Flow.resolve]
      rw [fixed]
      simp only [finish,ready.1,List.isEmpty_nil,↓reduceIte,observed]
      rw [ready.2]
      change Flow.resolve w es (Contracts.Rows.Caller.dispatch c e.dir q (Query.fallback c q
        (ThorShipReads.run w (bindings q.visited)) (more p i))) = _
      rw [Contracts.Rows.Caller.dispatch,hit]
      rfl
  · simp [guard,allowed] at ok
    contradiction

def rowProbe (w : World) (p : Platform) (i : Origins.Prepared) (n : Nat) : Option Cause :=
  (rowDecision w p i n).bind Contracts.Rows.Caller.Judgment.error?

theorem rowFailure {w p i n cause} (ok : rowProbe w p i n = some cause)
    (more : Flow.Source) (es : List Effect) :
    Flow.resolve w es (extend more p i) = some (.invalid cause []) := by
  obtain ⟨result,hit,err⟩ := Option.bind_eq_some_iff.mp ok
  cases result with
  | accepted _ _ => simp [Contracts.Rows.Caller.Judgment.error?] at err
  | invalid c =>
    change some c = some cause at err
    cases err
    exact rowSelected hit more es

end Production.Standard.Packages
