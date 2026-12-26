import P3Walk
import P3Host
import ThorSemanticSites

/- Lexical information is built from the actual packet, including the
   position columns outside the syntax tree. A lookup is a local candidate
   until activity, imports, promotions and specialization are established.
   Only an ordinary, unconditionally present local write is decided here. -/
namespace Production.Locals
open PartC (Site Platform)
open ThorFrontDiscovery (Entry)
open ThorFrontParse (Packet)
open ThorFrontResolve (rows interval ids observe)
open ThorSemanticSites (File directWrites target kind site locked)
set_option autoImplicit false

structure Sheet where
  file : Entry
  syntaxFile : File

def make (e : Entry) (t : Packet) (d : ThorFrontGrammar.Details) : Sheet :=
  ⟨e,⟨e.raw,ThorSyntaxPacket.assemble (t,d),observe t.input⟩⟩

def index (pair : Entry × Packet) : Option Sheet := do
  let (e,t) := pair
  guard (ThorFrontResolve.valid e.raw (rows t.input))
  return make e t (← ThorFrontGrammar.details e.raw t)

def pages (ts : Syntax.Trees) := ts.mapM index

theorem indexed {e t page} : index (e,t) = some page ↔
    ThorFrontResolve.valid e.raw (rows t.input) = true ∧
    ∃ d, ThorFrontGrammar.PositionEvidence e.raw t d ∧ make e t d = page := by
  simp [index,guard,Option.bind_eq_some_iff,← ThorFrontGrammar.positionsExact]

theorem atPage {ts ps} (ok : pages ts = some ps) (s : Sheet) :
    s ∈ ps ↔ ∃ e t, (e,t) ∈ ts ∧ index (e,t) = some s := by
  simpa only [Prod.exists] using ThorFrontPackage.image ok s

theorem unique {e t a b} (left : index (e,t) = some a) (right : index (e,t) = some b) :
    a = b := Option.some.inj (left.symm.trans right)

-- First visible candidate, including the precise name slot. Preserve
-- negative lookups and skip synthetic, zero-width rows.
def candidate (t : Packet) (i : Nat) : Option (Nat × Nat) := do
  let w := rows t.input
  let r ← w[i]?
  if r.kind == "Ident" && r.span.1 < r.span.2 then
    (ThorFrontLookup.search r.name ((ThorFrontFrames.lexical w w.length i).map
      (ThorFrontResolve.buckets t.input i))).map (fun c => (c.declaration,c.slot))
  else none

theorem observed {e t s} (ok : index (e,t) = some s) {i r} (hit : (rows t.input)[i]? = some r) :
    target s.syntaxFile i = candidate t i := by
  obtain ⟨valid,d,_,rfl⟩ := indexed.mp ok
  have row := ThorFrontResolve.observed
    (ThorFrontResolve.exact.mpr ⟨valid,rfl⟩) hit
  change ((observe t.input)[i]?.bind (·.2.2.1)) = _
  rw [row]
  simp only [candidate,hit]
  rfl

def Sheet.atSite (s : Sheet) (i : Nat) : Site :=
  (Origins.key s.file.dir s.file.name,interval s.syntaxFile.w i)

structure Write where
  occurrence : Site
  declaration : Site
  slot : Site
  immutable : Bool
  deriving DecidableEq, Repr

def direct (s : Sheet) (i : Nat) : Option Write := do
  let f := s.syntaxFile
  let (d,slot) ← target f i
  guard (kind f d == "Declaration" && (ids f.l d).contains slot)
  -- A conditional block, foreign declaration or special binder must
  -- pass through the general checker before a decision can be made.
  let up := ThorFrontResolve.ancestors f.w f.w.length
  guard ((up i).all fun j =>
    ["Assignment","Block","Procedure","Declaration","File"].contains (kind f j))
  let owner ← f.w[d]?.bind (·.parent)
  guard (kind f owner == "Block" && (up i).contains owner)
  guard ((site f d).last ≤ (site f i).first)
  return ⟨s.atSite i,s.atSite d,s.atSite slot,locked f d⟩

def writes (s : Sheet) := (directWrites s.syntaxFile).filterMap (direct s)
def cause (w : Write) : Cause :=
  ⟨"check","binding-immutable",w.occurrence,[w.slot]⟩

def errors (ps : List Sheet) :=
  ((ps.flatMap writes).filter Write.immutable).map cause

theorem located {s w} (mem : w ∈ writes s) :
    ∃ i d slot, i ∈ directWrites s.syntaxFile ∧
      target s.syntaxFile i = some (d,slot) ∧
      w = ⟨s.atSite i,s.atSite d,s.atSite slot,locked s.syntaxFile d⟩ := by
  obtain ⟨i,atLhs,done⟩ := List.mem_filterMap.mp mem
  simp only [direct,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at done
  obtain ⟨⟨d,slot⟩,hit,_,_,_,_,_,_,_,_,_,_,rfl⟩ := done
  exact ⟨i,d,slot,atLhs,hit,rfl⟩

theorem forbidden {s ps w} (page : s ∈ ps) (mem : w ∈ writes s) (yes : w.immutable) :
    cause w ∈ errors ps := List.mem_map.mpr
      ⟨w,List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨s,page,mem⟩,yes⟩,rfl⟩

end Production.Locals

namespace Production.Locals
open PartC (Platform)
open ThorShipReads (run)
set_option autoImplicit false

-- On an earlier syntax error, a reader can report a cause or leave the
-- judgment open. It cannot claim that a partial tree is an executable.
inductive Problem where
  | options
  | incomplete (position : Physical.Walk)

abbrev Failure := Option (Cause × List Cause)
def failureReading : Failure → Reading
  | none => .outside
  | some (c,cs) => .rejects c cs

structure Rules where
  failure : Platform → Origins.Prepared → Problem → ThorShipReads.Task Failure
  plan : Platform → Origins.Prepared → List Sheet → Host.Plan

-- Resolve mandatory direct writes before calling the host. Even a
-- diverging job cannot remove a rejection already established here.
def Rules.start (laws : Rules) (p input ps) :=
  match errors ps with
  | [] => laws.plan p input ps
  | c::cs => Host.Plan.refuse c cs

noncomputable def Rules.analyze (laws : Rules) (p input ps) :=
  Host.analyze (laws.plan p input ps)

noncomputable def judge (laws : Rules) (p : Platform) (input : Origins.Prepared) :
    Syntax.View → ThorShipReads.Task Reading
  | .options => ThorShipReads.bind (laws.failure p input .options) fun e => .done (failureReading e)
  | .incomplete pos =>
    ThorShipReads.bind (laws.failure p input (.incomplete pos)) fun e => .done (failureReading e)
  | .complete ts =>
    match pages ts with
    | none => .fail
    | some ps => Host.analyze (laws.start p input ps)

theorem refusal {ps c cs} (fixed : errors ps = c::cs) (laws : Rules) (p input w) :
    run w (Host.analyze (laws.start p input ps)) = some (.rejects c cs) := by
  apply Host.returns.mpr
  simp only [Rules.start,fixed,Host.schedule,run]

theorem complete {laws p input w ts program} :
    run w (judge laws p input (.complete ts)) = some (.accepts program) ↔
      ∃ ps, pages ts = some ps ∧ run w (laws.analyze p input ps) = some (.accepts program) ∧
        errors ps = [] := by
  cases h : pages ts with
  | none => simp [judge,h,run]
  | some ps =>
    simp only [judge,h,Option.some.injEq,exists_eq_left']
    cases g : errors ps with
    | nil => simp [Rules.analyze,Rules.start,g]
    | cons c cs => simp [refusal g]

theorem noPartial {laws p input w view program}
    (ok : run w (judge laws p input view) = some (.accepts program)) :
    ∃ ts ps, view = .complete ts ∧ pages ts = some ps ∧
      run w (laws.analyze p input ps) = some (.accepts program) ∧ errors ps = [] := by
  cases view with
  | complete ts =>
    obtain ⟨ps,h,rest⟩ := complete.mp ok
    exact ⟨ts,ps,rfl,h,rest⟩
  | options | incomplete =>
    simp only [judge,ThorShipReads.chain,Option.bind_eq_some_iff,run,Option.some.injEq] at ok
    obtain ⟨e,_,eq⟩ := ok
    cases e <;> contradiction

theorem noFrozen {laws p input w ts program ps s wr}
    (yes : run w (judge laws p input (.complete ts)) = some (.accepts program))
    (built : pages ts = some ps) (file : s ∈ ps) (mem : wr ∈ writes s) :
    wr.immutable = false := by
  obtain ⟨other,h,_,ok⟩ := complete.mp yes
  cases Option.some.inj (built.symm.trans h)
  cases b : wr.immutable with
  | false => rfl
  | true =>
    have error := forbidden file mem b
    rw [ok] at error
    contradiction

theorem refuses {ts ps s wr} (built : pages ts = some ps) (file : s ∈ ps)
    (mem : wr ∈ writes s) (fixed : wr.immutable = true) (laws p input world) :
    ∃ c cs, run world (judge laws p input (.complete ts)) = some (.rejects c cs) ∧
      cause wr ∈ c::cs := by
  have hit := forbidden file mem fixed
  cases h : errors ps with
  | nil => rw [h] at hit; contradiction
  | cons c cs =>
    rw [h] at hit
    refine ⟨c,cs,?_,hit⟩
    simp only [judge,built]
    exact refusal h _ _ _ _

end Production.Locals

namespace Production.Locals
open ThorFrontLookup (Admits)
open ThorFrontResolve (rows buckets)
open ThorFrontFrames (lexical)
open ThorSemanticSites (target)
set_option autoImplicit false

-- The ordinal of the declaration alone does not identify a binder.
-- Require the exact slot, and rule out each earlier eligible candidate.
theorem first {e t s} (ok : index (e,t) = some s) {i r}
    (row : (rows t.input)[i]? = some r) (id : r.kind = "Ident") (real : r.span.1 < r.span.2)
    {d slot} (hit : target s.syntaxFile i = some (d,slot)) :
    ∃ c : ThorFrontLookup.Candidate, ∃ before after, c.declaration = d ∧ c.slot = slot ∧ Admits r.name c ∧
      ((lexical (rows t.input) (rows t.input).length i).map (buckets t.input i)).flatten =
        before ++ c :: after ∧ ∀ b ∈ before, ¬Admits r.name b := by
  rw [observed ok row] at hit
  simp only [candidate,row,Option.bind_eq_bind,Option.bind_some,id,beq_self_eq_true,
    real,decide_true,Bool.and_self,↓reduceIte,Option.map_eq_some_iff,Prod.mk.injEq] at hit
  obtain ⟨c,chosen,decl,name⟩ := hit
  obtain ⟨yes,bs,rest,eq,no⟩ := (ThorFrontLookup.first ..).mp chosen
  exact ⟨c,bs,rest,decl,name,yes,eq,no⟩

-- Compare the semantic slot with every corresponding binding on the
-- actual route. A missing use or two competing identities both fail.
def agrees (bindings : List PartC.Binding) (w : Write) :=
  (∃ b ∈ bindings, b.useSite = w.occurrence) ∧
  ∀ b ∈ bindings, b.useSite = w.occurrence → b.declaration = w.slot

def Recorded (t : PartC.Typed) :=
  ∃ ps, pages t.packets = some ps ∧ ∀ s ∈ ps, ∀ w ∈ writes s, agrees t.bindings w

theorem selects {t ps s w} (recorded : Recorded t) (ordered : pages t.packets = some ps)
    (file : s ∈ ps) (used : w ∈ writes s) :
    (∃ b ∈ t.bindings, b.useSite = w.occurrence ∧ b.declaration = w.slot) ∧
    ∀ b ∈ t.bindings, b.useSite = w.occurrence → b.declaration = w.slot := by
  obtain ⟨sheets,h,all⟩ := recorded
  cases Option.some.inj (h.symm.trans ordered)
  obtain ⟨⟨b,mem,place⟩,only⟩ := all _ file _ used
  exact ⟨⟨b,mem,place,only b mem place⟩,only⟩

end Production.Locals
