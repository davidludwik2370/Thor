import P3Inventory
import P3Execution
import P3Index

/- Production extent cannot be established by checking scope strings or
   running the library examples. These are additional obligations on every
   actual route. Semantics still needs its separate implementation review. -/
namespace Production.Extent
open PartC
set_option autoImplicit false

def atSource (tree : Tree) (b : Binding) :=
  inside tree b.useSite ∧ inside tree b.declaration ∧
  ∀ pair ∈ b.permissions, inside tree pair.1

def selectedFiles (x : Input) (r : Route) :=
  ThorFrontDiscovery.valid r.selected.image = true ∧
  r.selected.image.overlay = x.overlays ∧
  ∀ f ∈ ThorFrontDiscovery.files r.selected.image,
    Physical.effective x (.file f.dir f.name) = some (.data f.raw)

def registeredSites (s : Interface) (a : Attempt) (x : Input) (r : Route) :=
  let files := s.originals a.platform x ++ r.selected.sdk
  Inventory.Packets r.selected r.checked ∧
  Inventory.InReading (s.originals a.platform x) r.checked ∧
  Locals.Recorded r.checked ∧
  (∀ p ∈ r.checked.packets, p.1 ∈ ThorFrontDiscovery.files r.selected.image ∧
    ThorFrontRoles.Ordered (ThorFrontResolve.rows p.2.input)) ∧
  (∀ site ∈ r.checked.active, inside files site) ∧
  (∀ b ∈ r.checked.bindings, atSource files b) ∧
  (∀ edge ∈ r.checked.graph, atSource files edge.1 ∧ ∀ b ∈ edge.2, atSource files b)

def lowering (s : Interface) (a : Attempt) (x : Input) (r : Route) :=
  let files := s.originals a.platform x ++ r.selected.sdk
  (∀ p ∈ r.translated.pieces, inside files p.origin ∧ Inventory.Copied files p ∧
    ∀ b, p.binding = some b → b ∈ r.checked.bindings) ∧
  s.raw.host a.platform x r.translated.hostTrace

def printed (r : Route) :=
  Delivery.assemble r.translated r.emitted.resources = some r.emitted ∧
  r.delivered.hostTrace = r.emitted.hostTrace ∧
  (∀ k v, (k,v) ∈ r.translated.helpers →
    lookupHelper k (r.emitted.files ++ r.emitted.resources) = some v)

def handedOff (x : Input) (t : Target) :=
  (t.files.map Prod.fst).Nodup ∧
  if x.argv.head? = some "transpile" then generationOnly t
  else ∃ cmd earlier, t.command = some cmd ∧ t.launches = earlier ++ [(cmd,t.files)]

-- Internal obligations are quantified over every *reachable* cut on a
-- valid request. Existence is proved separately by routeAvailable.
structure Internal (d : Development) : Prop where
  physical : ∀ a x r, d.compiler.allowed a x → d.contract.raw.valid a.platform x →
    actual d.compiler a x r → selectedFiles x r
  declarations : ∀ a x r, d.compiler.allowed a x → d.contract.raw.valid a.platform x →
    actual d.compiler a x r → registeredSites d.contract a x r
  origins : ∀ a x r, d.compiler.allowed a x → d.contract.raw.valid a.platform x →
    actual d.compiler a x r → lowering d.contract a x r
  helpers : ∀ a x r, d.compiler.allowed a x → d.contract.raw.valid a.platform x →
    actual d.compiler a x r → printed r
  cold : ∀ a x r, d.compiler.allowed a x → d.contract.raw.valid a.platform x →
    actual d.compiler a x r → handedOff x r.delivered
  ordinary : ∀ a x t, d.compiler.allowed a x → d.contract.raw.valid a.platform x →
    d.compiler.ordinary a x = .done t → handedOff x t

-- These properties apply to the entire extent, including combinations.
-- There is no "uses feature" filter supplied by a compiler pass.
def AllRoutes (d : Development) :=
  ∀ a x, d.compiler.allowed a x → d.contract.raw.valid a.platform x →
    ∃ b r target, b.platform = a.platform ∧ b.past = [] ∧
      actual d.compiler b x r ∧ Meaningful d.compiler a.platform x r ∧
      d.boundary.native a x = .done target ∧
      Preserves d.compiler.odin d.compiler.odin a.platform r.delivered target ∧
      Preserves d.contract.raw d.boundary.odin a.platform x target

theorem completeRoute {d} (h : Development.Correspondence d) : AllRoutes d := by
  intro a x ok valid
  obtain ⟨b,r,t,env,_,empty,ran,good,delivered,fromCold,⟨final.toRefines,final.required,final.host⟩⟩ :=
    ordinaryRoute (d.branches h) ok valid
  rw [(d.ground h).shipped] at delivered
  exact ⟨b,r,t,env,empty,ran,good,delivered,fromCold,⟨final.toRefines,final.required,final.host⟩⟩

-- The seven intersections must use the same project, declaration choices,
-- helpers, host evaluation, permission map and actual result. An existential
-- per property could pick one fresh revision for each observation.
structure Together (d : Development) (a : Attempt) (x : Input) (src : Program)
    (b : Attempt) (r : Route) (t : Target) (cold hot : Program) : Prop where
  samePlatform : b.platform = a.platform
  allowed : d.compiler.allowed b x
  fresh : b.past = []
  passes : actual d.compiler b x r
  inputs : selectedFiles x r
  graph : registeredSites d.contract b x r
  pieces : lowering d.contract b x r
  resources : printed r
  handoff : handedOff x r.delivered
  ordinary : handedOff x t
  choices : Meaningful d.compiler a.platform x r
  reply : Extraction.Accounted d.machine d.codec a x
  native : d.boundary.native a x = .done t
  replay : d.service.run a x = .done t
  coldImage : d.contract.target a.platform (imageOf r.delivered) = some cold
  actualImage : d.contract.target a.platform (imageOf t) = some hot
  isolated : Execution.Same src cold r.delivered
  current : Execution.Same src hot t
  reuse : Preserves d.compiler.odin d.compiler.odin a.platform r.delivered t

def Interactions (d : Development) :=
  ∀ a x src, d.compiler.allowed a x → d.contract.source a.platform x = .accepts src →
    ∃ b r t cold hot, Together d a x src b r t cold hot

theorem combine {d} (h : Development.Correspondence d) (checks : Internal d) :
    Interactions d := by
  intro a x src allowed read
  have valid : d.contract.raw.valid a.platform x := by
    change (d.contract.source a.platform x).accepted
    rw [read]; trivial
  obtain ⟨b,r,t,env,inB,empty,ran,good,produced,reuse,hot⟩ :=
    ordinaryRoute (d.branches h) allowed valid
  have origin : d.contract.raw.valid b.platform x := env.symm ▸ valid
  obtain ⟨left,parsed⟩ := (imageAccepted d.contract a.platform r.delivered).mp good.final.valid
  obtain ⟨right,compiled⟩ := (imageAccepted d.contract a.platform t).mp hot.valid
  have covered := h.observed a x ⟨allowed,.inl valid⟩
  refine ⟨b,r,t,left,right,env,inB,empty,ran,checks.physical b x r inB origin ran,
    checks.declarations b x r inB origin ran,checks.origins b x r inB origin ran,
    checks.helpers b x r inB origin ran,checks.cold b x r inB origin ran,
    checks.ordinary a x t allowed valid produced,good,covered,produced,?_,parsed,compiled,
    (Execution.exactMeaning read parsed).mp ?_,(Execution.exactMeaning read compiled).mp ?_,reuse⟩
  · exact (Extraction.same covered).symm.trans produced
  · exact ⟨good.final.toRefines,good.final.required,good.final.host⟩
  · exact ⟨hot.toRefines,hot.required,hot.host⟩

-- The scope table identifies a theorem and its inputs. Requiring the
-- complete, unfiltered program law even for a model row rules out using
-- a narrowly successful fragment as the implementation argument.
def obligation (d : Development) (t : Ticket) : Prop :=
  Interactions d ∧
  if t.rule = "production" then
    d.Correspondence ∧ Coherent d.contract ∧ Internal d
  else if t.rule = "companion" then
    Internal d ∧ AllRoutes d
  else if t.rule = "composition" then
    AllRoutes d ∧ Internal d ∧ CheckedDelivery d.contract.raw d.boundary
  else AllRoutes d ∧ CheckedDelivery d.contract.raw d.boundary

def justifies (d : Development) := Register.justifies Register.rows (obligation d)

structure Conditions (d : Development) : Prop where
  native : d.Correspondence
  total : Coherent d.contract
  intermediate : Internal d
  refusal : Deferred d.contract.raw d.boundary

theorem unfiltered {d : Development} (h : Conditions d) (t : Ticket) : obligation d t := by
  have route := completeRoute h.native
  have result := d.conditional h.native h.refusal
  refine ⟨combine h.native h.intermediate,?_⟩
  split
  · exact ⟨h.native,h.total,h.intermediate⟩
  split
  · exact ⟨h.intermediate,route⟩
  split
  · exact ⟨route,h.intermediate,result⟩
  · exact ⟨route,result⟩

theorem entries {d : Development} (h : Conditions d)
    (nonempty : ∀ r ∈ Register.rows, r.claims ≠ [] ∨ r.needs ≠ []) :
    ∃ entries : List (Subtype (justifies d)), audit Register.registered entries = true := by
  apply (Register.submit ..).mpr
  intro t mem
  rw [← Register.exactKeys] at mem
  obtain ⟨r,m,rfl⟩ := List.mem_map.mp mem
  exact ⟨r,m,rfl,Register.evidence r (nonempty r m),unfiltered h _,fun u _ => unfiltered h u⟩

end Production.Extent
