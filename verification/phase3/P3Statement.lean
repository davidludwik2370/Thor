import P3Launch

/- The public claim mentions no auxiliary compiler passes, proof strategy,
   tickets, certificates, caches chosen by the proof author or driver model.
   The language and environment must be fixed before starting any proof.
   The code of Thor is the reviewed tree, even in the negative direction. -/
namespace Production.Statement
open PartC
set_option autoImplicit false

variable (s : Origins.Specification) (cpu : Native.Processor)

def admitted (a : Attempt) (x : Input) :=
  s.resources a.platform x ∧ s.scheduling a

noncomputable def run := Native.evaluate cpu Revision.sources
noncomputable def boundary := s.contract.boundary (run cpu)

def ReadsAtExit (a : Attempt) (x : Input) (y : Target) (v : Option Program) :=
  ∃ r policy, Native.ObservedFiles cpu a x y r ∧
    Origins.configuration s.thor a.platform x = some policy ∧
    y.settings = r.entry.prefix ++ policy.encode ∧
    ThorShipReads.run (Surface.contents r.visible)
      (s.reader a.platform (r.entry.prefix ++ policy.encode)) = some v

theorem entrySource {a x y answer} (read : ReadsAtExit s cpu a x y answer) :
    ∃ r policy bytes, Native.ObservedFiles cpu a x y r ∧
      Origins.configuration s.thor a.platform x = some policy ∧
      y.settings = r.entry.prefix ++ policy.encode ∧
      Start.Complete r.visible (Start.root r.entry) bytes ∧
      ThorShipReads.run (Surface.contents r.visible)
        (s.odin a.platform ⟨Start.root r.entry,.image policy⟩ bytes) = some answer := by
  obtain ⟨r,opts,obs,policy,eq,checked⟩ := read
  obtain ⟨tree,same,result⟩ := Start.entryRead (interpret := s.odin) checked
  exact ⟨r,opts,tree,obs,policy,eq,same,result⟩

def Positive (name text : String) :=
  ∃ a x state, Witness.plain name text x ∧ a.past = [] ∧
    admitted s a x ∧ admitted s a (paired x) ∧
    s.contract.raw.valid a.platform x ∧ s.contract.raw.valid a.platform (paired x) ∧
    s.contract.raw.permits a.platform x (.start [] state)

def Negative :=
  ∃ a x, Witness.plain "quad.thor" Pilot.forbidden x ∧ a.past = [] ∧
    admitted s a x ∧ admitted s a (paired x) ∧
    s.contract.raw.rejects a.platform x ∧ s.contract.raw.rejects a.platform (paired x)

-- A proof for arbitrary valid inputs also owes a unique successful syntax
-- derivation, without access to a compiler-selected snapshot. The same
-- real inputs must supply the source names and the diagnostic bytes.
def SourceProject (p : Platform) (x : Input) (trees : Syntax.Trees) :=
  Syntax.Project p x trees ∧
    (trees.map (fun pair => pair.1.key)).Nodup ∧
    ∀ e packet, (e,packet) ∈ trees →
      (Origins.originals s.thor p x).lookup (Origins.key e.dir e.name) = some e.raw ∧
      ThorFrontResolve.valid e.raw (ThorFrontResolve.rows packet.input)

structure Full : Prop where
  source : ∀ a x, admitted s a x → s.contract.raw.valid a.platform x →
    ∃ trees, SourceProject s a.platform x trees
  coherent : Coherent s.contract
  control : Positive s "quad.thor" Pilot.source
  warning : Positive s "unused_block.thor" Witness.unused
  invalid : Negative s
  delivery : CheckedDelivery s.contract.raw (boundary s cpu)
  ordinary : ∀ a x src, admitted s a x → Origins.classify s.thor a.platform x = .accepts src →
    ∃ y dst, run cpu a x = .done y ∧
      s.contract.target a.platform (imageOf y) = some dst ∧ Execution.Same src dst y
  checked : ∀ a x src, admitted s a x → ¬Production.generation x →
    Origins.classify s.thor a.platform x = .accepts src →
    ∃ y dst, run cpu a x = .done y ∧ Launch.Last s a.platform x.cwd y dst ∧ Execution.Same src dst y
  generation : ∀ a x src, admitted s a x → Production.generation x →
    Origins.classify s.thor a.platform x = .accepts src →
    ∃ y dst, run cpu a x = .done y ∧ generationOnly y ∧
      ReadsAtExit s cpu a x y (some dst) ∧ Execution.Same src dst y
  intermediate : ∀ a x y, admitted s a x → Production.generation x →
    s.contract.raw.rejects a.platform x → run cpu a x = .done y →
      generationOnly y ∧ ReadsAtExit s cpu a x y none
  original : ∀ a x, admitted s a x → s.contract.raw.rejects a.platform x →
    ∃ checked ds, (if x.argv.head? = some "transpile" then paired x else x) = checked ∧
      run cpu a checked = .refused ds ∧ ds ≠ [] ∧
      (∃ n ∈ ds, appropriate (Origins.classify s.thor) a.platform x n) ∧
      ∀ n ∈ ds, Origins.Original x n.primary ∧ ∀ k ∈ n.related, Origins.Original x k

open Scaffold
theorem positive {p : Parts} {name text} (h : Witness.Positive p name text) :
    Positive p.spec name text := by
  obtain ⟨a,x,state,input,⟨fresh,allow,allowed,_⟩,rest⟩ := h
  exact ⟨a,x,state,input,fresh,allow,allowed,rest⟩

theorem derive (p : Parts) (h : Proofs p) (good : Witness.RequiredInputs p)
    (bad : Witness.InvalidInput p) (launch : Launch.Law p.spec p.machine) : Full p.spec p.machine where
  source a x ok valid := by
    obtain ⟨b,r,_,env,allowed,_,ran,_,_,_,_⟩ :=
      ordinaryRoute ((develop p).branches h.steps) (a := a) (x := x) ok valid
    have readable : p.contract.raw.valid b.platform x := env.symm ▸ valid
    obtain ⟨packets,originals,_⟩ := h.links.declarations b x r allowed readable ran
    rw [← env]
    exact ⟨r.checked.packets,Inventory.sourceProject (d := p.driver) ran.1 packets,
      packets.unique,fun e t hit => ⟨originals e t hit,packets.checked e t hit⟩⟩
  coherent := h.extent
  control := positive good.1
  warning := positive good.2
  invalid := by
    obtain ⟨a,x,input,⟨fresh,allow,allowed,_⟩,rest⟩ := bad
    exact ⟨a,x,input,fresh,allow,allowed,rest⟩
  delivery := (root p h).1
  ordinary := Execution.runtime h.steps
  checked a x src allowed check read := by
    have valid : p.spec.contract.raw.valid a.platform x := by
      change (Origins.classify p.spec.thor a.platform x).accepted
      rw [read]; trivial
    obtain ⟨y,dst,sent,parsed,same⟩ := Execution.runtime h.steps a x src allowed read
    obtain ⟨code,physical,agrees⟩ := launch a x y dst allowed.1 allowed.2 check valid sent parsed
    exact ⟨y,code,sent,physical,Launch.transport same agrees⟩
  generation a x src allowed emit read := by
    have valid : p.contract.raw.valid a.platform x := by
      change (Origins.classify p.spec.thor a.platform x).accepted
      rw [read]; trivial
    obtain ⟨y,dst,ok,only,⟨r,session,obs,_,eq,policy,covered⟩,parsed,pres⟩ :=
      direct p h a x allowed emit valid
    refine ⟨y,dst,ok,only,⟨r,options session,obs,policy,eq,?_⟩,
      (Execution.exactMeaning (s := p.contract) read parsed).mp pres⟩
    obtain ⟨v,selected,visible⟩ := Surface.stable covered
    change (ThorShipReads.run (Surface.contents y.files)
        (p.contract.reader a.platform y.settings)).join = some dst at parsed
    rw [selected] at parsed
    change v = some dst at parsed
    change y.settings = r.entry.prefix ++ (options session).encode at eq
    rw [← eq]
    exact visible.trans (congrArg some parsed)
  intermediate a x y allowed emit rejected sent := by
    obtain ⟨_,_,_,result⟩ := h.deferred a x allowed emit rejected
    change (published p).native a x = _ at sent
    rw [sent] at result
    obtain ⟨r,session,obs,read,refusal⟩ := unusable h allowed emit rejected sent
    obtain ⟨_,read',settings,policy⟩ := h.settings a x y r allowed emit sent obs
    rw [read] at read'
    cases read'
    exact ⟨result.1,r,options session,obs,policy,settings,refusal⟩
  original := diagnostics p h

-- Determinism includes the reply to each adaptive lookup and the final
-- physical snapshot. The public statement cannot choose another receipt.
theorem oneExit {q log last store n out}
    (prefix1 : Native.Prefix cpu q log last store)
    (exit1 : cpu.step last = .exit n out) {last' store' n' out'}
    (prefix2 : Native.Prefix cpu q log last' store')
    (exit2 : cpu.step last' = .exit n' out') : out = out' := by
  induction prefix1 with
  | here =>
    cases prefix2 with
    | here => rw [exit1] at exit2; cases exit2; rfl
    | step moved _ | query moved _ => rw [exit1] at moved; contradiction
  | step moved rest ih | query moved rest ih =>
    cases prefix2 with
    | here => rw [moved] at exit2; contradiction
    | step other tail | query other tail =>
      rw [moved] at other
      cases other <;> exact ih exit1 tail
theorem uniqueReceipt {a x y y' r r'}
    (first : Native.ObservedFiles cpu a x y r)
    (second : Native.ObservedFiles cpu a x y' r') : r = r' := by
  obtain ⟨_,_,_,_,built,left,stop,_⟩ := first
  obtain ⟨_,_,_,_,other,right,end',_⟩ := second
  rw [built] at other
  cases other
  exact Option.some.inj (oneExit cpu left stop right end')

theorem uniqueReading {a x y v y' v'}
    (first : ReadsAtExit s cpu a x y v) (second : ReadsAtExit s cpu a x y' v') :
    v = v' := by
  obtain ⟨_,_,obs,opts,_,read⟩ := first
  obtain ⟨_,_,obs',opts',_,read'⟩ := second
  cases uniqueReceipt cpu obs obs'
  rw [opts] at opts'
  cases opts'
  exact Option.some.inj (read.symm.trans read')

-- A successful checked retry can never prove this obligation. No model
-- of the auxiliary passes is required to refute the production claim.
theorem counterexample {a x src y} (allow : admitted s a x) (emit : generation x)
    (read : Origins.classify s.thor a.platform x = .accepts src)
    (rejected : ReadsAtExit s cpu a x y none) : ¬Full s cpu := by
  intro ok
  obtain ⟨_,_,_,_,accepted,_⟩ := ok.generation a x src allow emit read
  cases uniqueReading s cpu accepted rejected

end Production.Statement
