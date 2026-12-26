import P3Goals

/- Expose the two actual inputs of a successful generation. The argument
   decoder, source filesystem, initial settings, returned bytes, native
   call, its working directory and the semantic conclusion are all for
   this invocation. These are consequences, not further proof slots. -/
namespace Production.Statement
open PartC
set_option autoImplicit false

variable {s : Origins.Specification} {cpu : Native.Processor}
variable {a : Attempt} {x : Input} {src : Program}

theorem receipt {platform policy result}
    (selected : Origins.configuration s.thor platform x = some policy)
    (read : Origins.classify s.thor platform x = result) :
    ∃ input, ThorShipReads.run (Physical.effective x)
        (Origins.prepare platform (Origins.request x)) = some input ∧
      Argv.parse x.argv = some input.command ∧
      ThorShipReads.run (Physical.effective x) (Physical.files input.root) = some input.entries ∧
      policy = input.settings platform ∧ input.cwd = x.cwd ∧
      ∃ n view, ThorShipReads.run (Physical.effective x) (Syntax.read platform input n) = some view ∧
        ThorShipReads.run (Physical.effective x) (s.thor platform input view) = some result := by
  unfold Origins.configuration at selected
  obtain ⟨⟨⟨options,answer⟩,log⟩,got,rfl⟩ := Option.map_eq_some_iff.mp selected
  simp only [Origins.classify,got] at read
  obtain ⟨input,prepared,argv,files,settings,reply⟩ := Origins.readInput got
  exact ⟨input,prepared,argv,files,settings,(Origins.prepared prepared).2.1.symm,read ▸ reply⟩

-- For every valid invocation, the independently classified source was
-- interpreted at the unique complete syntax tree list, even if the
-- interpreter also handles malformed or partial views for diagnostics.
theorem interpreted (full : Full s cpu) (ok : admitted s a x)
    (read : Origins.classify s.thor a.platform x = .accepts src) :
    ∃ input trees, SourceProject s a.platform x trees ∧
      ThorShipReads.run (Physical.effective x) (Origins.prepare a.platform (Origins.request x)) =
        some input ∧
      ThorShipReads.run (Physical.effective x) (s.thor a.platform input (.complete trees)) =
        some (.accepts src) := by
  have valid : s.contract.raw.valid a.platform x := by
    change (Origins.classify s.thor a.platform x).accepted
    rw [read]; trivial
  obtain ⟨trees,project⟩ := full.source a x ok valid
  have observed : ∃ answer, Origins.observe s.thor a.platform x = some answer := by
    unfold Origins.classify at read
    split at read
    · exact ⟨_,by assumption⟩
    · contradiction
  obtain ⟨⟨⟨opts,answer⟩,log⟩,logRead⟩ := observed
  have settings : Origins.configuration s.thor a.platform x = some opts := by
    simp [Origins.configuration,logRead]
  obtain ⟨input,taken,_,_,_,_,n,view,seen,evaluated⟩ := receipt settings read
  obtain ⟨k,ready⟩ := Syntax.completed project.1 taken
  have actual := Search.runs (Syntax.grows a.platform input n (n+k) (by omega)) seen
  have complete := Search.runs (Syntax.grows a.platform input k (n+k) (by omega)) ready
  rw [complete] at actual
  cases actual
  exact ⟨input,trees,project,taken,evaluated⟩

def Exact (s : Origins.Specification) (cpu : Native.Processor) (a : Attempt)
    (x : Input) (src : Program) :=
  ∃ input trees y returned bytes cmd dst,
    SourceProject s a.platform x trees ∧
    ThorShipReads.run (Physical.effective x) (Origins.prepare a.platform (Origins.request x)) =
      some input ∧
    Argv.parse x.argv = some input.command ∧
    ThorShipReads.run (Physical.effective x) (Physical.files input.root) = some input.entries ∧
    ThorShipReads.run (Physical.effective x) (s.thor a.platform input (.complete trees)) = some (.accepts src) ∧
    run cpu a x = .done y ∧ generationOnly y ∧ Native.ObservedFiles cpu a x y returned ∧
    y.settings = returned.entry.prefix ++ (input.settings a.platform).encode ∧
    Start.Complete returned.visible (Start.root returned.entry) bytes ∧
    ThorShipReads.run (Surface.contents returned.visible) (Odin.direct s.paths a.platform
      (Start.root returned.entry) (input.settings a.platform)) = some cmd ∧
    cmd.1 = Origins.tool a.platform input.command ∧ cmd.2.2 = [] ∧
    ThorShipReads.run (Surface.contents returned.visible)
      (s.engine a.platform x.cwd cmd bytes) = some (some dst) ∧ Execution.Same src dst y

theorem exactGeneration (full : Full s cpu) (ok : admitted s a x)
    (emit : generation x) (read : Origins.classify s.thor a.platform x = .accepts src) :
    Exact s cpu a x src := by
  obtain ⟨y,dst,done,only,seen,equal⟩ := full.generation a x src ok emit read
  obtain ⟨r,policy,files,disk,settings,opts,physical,odin⟩ := entrySource s cpu seen
  obtain ⟨input,prepared,parsed,bytes,eq,cwd,_⟩ := receipt settings read
  obtain ⟨other,trees,project,taken,judged⟩ := interpreted full ok read
  rw [prepared] at taken
  cases taken
  obtain ⟨cmd,selected,result,executable,env,_⟩ :=
    Odin.independent (policy := s.paths) (engine := s.engine) odin
  subst policy
  change ThorShipReads.run _ (s.engine _ input.cwd _ _) = _ at result
  rw [cwd] at result
  exact ⟨input,trees,y,r,files,cmd,dst,project,prepared,parsed,bytes,judged,done,only,disk,opts,physical,
    selected,executable,env,result,equal⟩

-- No resource hypothesis can depend on the cache history, competing
-- publications or choice of a particular finite scheduling prefix.
theorem allPrefixes (full : Full s cpu) {platform}
    (scope : s.resources platform x) (emit : generation x)
    (read : Origins.classify s.thor platform x = .accepts src)
    (past : List Edit) (concurrent : Nat → List Edit) (prefixChoices : List Nat) :
    ∃ a : Attempt, a.platform = platform ∧ a.past = past ∧ a.concurrent = concurrent ∧
      (∀ i, (h : i < prefixChoices.length) → a.choices i = prefixChoices[i]) ∧
      admitted s a x ∧ Exact s cpu a x src := by
  obtain ⟨attempt,fair,rfl,before,other,choices⟩ :=
    Schedule.anyHistory platform past concurrent prefixChoices
  have ok : admitted s attempt x := ⟨scope,fair⟩
  exact ⟨attempt,rfl,before,other,choices,ok,exactGeneration full ok emit read⟩

theorem actualError (full : Full s cpu) (scope : admitted s a x)
    (bad : s.contract.raw.rejects a.platform x) :
    ∃ checked ds n, (if x.argv.head? = some "transpile" then paired x else x) = checked ∧
      run cpu a checked = .refused ds ∧ n ∈ ds ∧ Origins.Original x n.primary ∧
      cause n ∈ (Origins.classify s.thor a.platform x).errors := by
  obtain ⟨checked,ds,e,actual,_,⟨n,mem,why⟩,whereAt⟩ := full.original a x scope bad
  exact ⟨checked,ds,n,e,actual,mem,(whereAt n mem).1,why⟩

end Production.Statement

namespace Production.Witness
open PartC Scaffold
set_option autoImplicit false

-- Prevent a second same-named file or a redirected binding from serving
-- as the nonempty witness. These obligations refer to the read that
-- actually supplies the argument to the source judgment.
def BytesUsed (p : Platform) (x : Input) (name text : String) :=
  ∃ input, ThorShipReads.run (Physical.effective x)
      (Origins.prepare p (Origins.request x)) = some input ∧
    input.root = .single x.cwd name ∧
    input.entries = [⟨x.cwd,name,ThorFrontResolve.spelling text⟩] ∧
    input.command.flagsForSelection = []

theorem exactSingle {p a x name text}
    (options : optionFree p a x) (arg : x.argv[1]? = some name)
    (contents : Physical.effective x (.file x.cwd name) = some (.data (ThorFrontResolve.spelling text))) :
    BytesUsed a.platform x name text := by
  obtain ⟨session,ok,⟨file,pos,entry⟩,empty⟩ := options
  cases Option.some.inj (pos.symm.trans arg)
  obtain ⟨input,selected,root,_,flags,_,read⟩ := Load.sameEntry ok
  rw [entry] at read
  have real := (Physical.singleFile x _ _ _).mpr contents
  exact ⟨input,selected,root.symm.trans entry,Option.some.inj (read.symm.trans real),
    flags.symm.trans empty⟩

theorem exactBoth {p a x name text} (base : plain name text x) (h : both p a x) :
    BytesUsed a.platform x name text ∧ BytesUsed a.platform (paired x) name text := by
  obtain ⟨_,argv,physical,same⟩ := raw base
  exact ⟨exactSingle h.2.2.2.1 (by rw [base.1]; rfl) physical,
    exactSingle h.2.2.2.2 (by rw [argv]; rfl) (by rw [same]; exact physical)⟩

theorem warningBytes {s cpu} (h : Work.Realizes s cpu) :
    ∃ a x, Statement.admitted s a x ∧ Statement.admitted s a (paired x) ∧
      s.contract.raw.valid a.platform x ∧ s.contract.raw.valid a.platform (paired x) ∧
      BytesUsed a.platform x "unused_block.thor" unused ∧
      BytesUsed a.platform (paired x) "unused_block.thor" unused := by
  obtain ⟨_,_,_,_,_,_,proof⟩ := h
  obtain ⟨a,x,_,plainInput,scope,valid,checked,_⟩ := proof.acceptedExample.2
  exact ⟨a,x,scope.2.1,scope.2.2.1,valid,checked,exactBoth plainInput scope⟩

end Production.Witness

namespace Production.Statement
open PartC
set_option autoImplicit false

-- A missing OS reply, broken path lookup, and native rejection are
-- three different cases. Only the last can justify intermediate output.
theorem rejectedBytes {s cpu a x y} (full : Full s cpu) (scope : admitted s a x)
    (emit : generation x) (bad : s.contract.raw.rejects a.platform x)
    (sent : run cpu a x = .done y) :
    ∃ r policy files cmd, Native.ObservedFiles cpu a x y r ∧
      Origins.configuration s.thor a.platform x = some policy ∧
      Start.Complete r.visible (Start.root r.entry) files ∧
      ThorShipReads.run (Surface.contents r.visible)
        (Odin.direct s.paths a.platform (Start.root r.entry) policy) = some cmd ∧
      ThorShipReads.run (Surface.contents r.visible)
        (s.engine a.platform x.cwd cmd files) = some none := by
  obtain ⟨r,opts,files,disk,config,_,physical,odin⟩ :=
    entrySource s cpu (full.intermediate a x y scope emit bad sent).2
  obtain ⟨input,taken,_,_,eq,cwd,_⟩ := receipt (s := s) config rfl
  obtain ⟨cmd,selected,result,_⟩ :=
    Odin.independent (policy := s.paths) (engine := s.engine) odin
  have same : opts.cwd = x.cwd := (congrArg Options.cwd eq).trans cwd
  rw [same] at result
  exact ⟨r,opts,files,cmd,disk,config,physical,selected,result⟩

end Production.Statement

/- Characterize the active tree set without any work list, scheduling
   choice, worker count or ordering convention. A finite dependency path
   witnesses membership, even when packages contain cycles. -/
namespace Production.Reach
open PartC
open Physical
open ThorFrontDiscovery (Entry)
open ThorShipReads (World run)
set_option autoImplicit false

inductive Path (w : World) (f : Imports) (root : Request) : Request → Prop
  | start : Path w f root root
  | edge {parent es e qs q} : Path w f root parent →
      run w (files parent) = some es → e ∈ es → f e = some qs → q ∈ qs → Path w f root q

def From (w : World) (f : Imports) (root : Request) (e : Entry) :=
  ∃ q es, Path w f root q ∧ run w (files q) = some es ∧ e ∈ es

def pendingOrSeen (s : Walk) (q : Request) := q ∈ s.pending ∨ q ∈ s.visited

structure Invariant (w : World) (f : Imports) (root : Request) (s : Walk) : Prop where
  entry : pendingOrSeen s root
  reachable : ∀ q, pendingOrSeen s q → Path w f root q
  loaded : ∀ q ∈ s.visited, ∃ es, run w (files q) = some es ∧ es ⊆ s.sources
  fromRoot : ∀ e ∈ s.sources, From w f root e
  followed : ∀ e ∈ s.sources, ∃ qs, f e = some qs ∧ ∀ q ∈ qs, pendingOrSeen s q

variable {w : World} {f : Imports} {root : Request} {s : Walk}

theorem retained {q es e} (walked : Walked w f root s)
    (loaded : run w (files q) = some es) (member : e ∈ es) :
    e ∈ s.sources ++ unseen s.sources es := by
  by_cases old : e.key ∈ s.sources.map Entry.key
  · obtain ⟨other,mem,eq⟩ := List.mem_map.mp old
    have a := Load.eachRead walked other mem
    have b := Load.cameFrom loaded e member
    cases other; cases e
    simp only [Entry.key,Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    unfold Load.observed at a b
    rw [a] at b
    cases b
    exact List.mem_append_left _ mem
  · exact List.mem_append_right _ (List.mem_filter.mpr ⟨member,by simp [old]⟩)

theorem invariant (h : Walked w f root s) : Invariant w f root s := by
  induction h with
  | start =>
    constructor <;> simp [Physical.initial,pendingOrSeen]
    exact .start
  | @more s t walked needed ran ih =>
    cases queue : s.pending with
    | nil => contradiction
    | cons head rest =>
      have old (q) : pendingOrSeen s q ↔ q = head ∨ q ∈ rest ∨ q ∈ s.visited := by
        simp [pendingOrSeen,queue,or_assoc]
      by_cases seen : head ∈ s.visited
      · simp [Physical.advance,queue,seen,run] at ran
        subst t
        have same (q) : pendingOrSeen {s with pending := rest} q ↔ pendingOrSeen s q := by
          rw [old]
          change (_ ∨ _) ↔ _
          exact ⟨Or.inr,fun h => h.elim (fun eq => .inr (eq.symm ▸ seen)) id⟩
        refine ⟨(same _).mpr ih.entry,fun q h => ih.reachable q ((same q).mp h),
          ih.loaded,ih.fromRoot,?_⟩
        intro e mem
        obtain ⟨qs,read,all⟩ := ih.followed e mem
        exact ⟨qs,read,fun q k => (same _).mpr (all q k)⟩
      simp only [Physical.advance,queue,seen,↓reduceIte,ThorShipReads.chain,Option.bind_eq_some_iff] at ran
      obtain ⟨es,read,result⟩ := ran
      split at result
      · contradiction
      · rename_i groups queries
        simp only [run,Option.some.injEq] at result
        subst t
        let next : Walk := ⟨groups.flatten ++ rest,head::s.visited,s.sources ++ unseen s.sources es⟩
        have stays (q) : pendingOrSeen next q ↔ q ∈ groups.flatten ∨ pendingOrSeen s q := by
          rw [old]
          simp only [pendingOrSeen,next,List.mem_cons,List.mem_append]
          grind
        have path := ih.reachable head ((old _).mpr (.inl rfl))
        refine ⟨(stays _).mpr (.inr ih.entry),?_,?_,?_,?_⟩
        · intro q h
          rcases (stays q).mp h with left | previous
          · obtain ⟨qs,hq,member⟩ := List.mem_flatten.mp left
            obtain ⟨e,mem,gets⟩ := (ThorFrontPackage.image queries _).mp hq
            exact .edge path read (List.mem_filter.mp mem).1 gets member
          exact ih.reachable q previous
        · intro q h
          rcases List.mem_cons.mp h with rfl | prev
          · exact ⟨es,read,fun _ m => retained walked read m⟩
          obtain ⟨files,loaded,part⟩ := ih.loaded q prev
          exact ⟨files,loaded,fun _ m => List.mem_append_left _ (part m)⟩
        · intro e h
          rcases List.mem_append.mp h with prev | mem
          · exact ih.fromRoot e prev
          exact ⟨head,es,path,read,(List.mem_filter.mp mem).1⟩
        · intro e h
          rcases List.mem_append.mp h with prev | mem
          · obtain ⟨qs,got,all⟩ := ih.followed e prev
            exact ⟨qs,got,fun q m => (stays _).mpr (.inr (all q m))⟩
          have existsValue : ∃ qs, f e = some qs := by
            generalize unseen s.sources es = batch at queries mem
            clear stays next h
            induction batch generalizing groups with
            | nil => contradiction
            | cons a xs hyp =>
              simp only [List.mapM_cons,bind,Option.bind_eq_some_iff] at queries
              obtain ⟨v,hit,vs,hv,_⟩ := queries
              rcases List.mem_cons.mp mem with rfl | tail
              · exact ⟨_,hit⟩
              exact hyp _ hv tail
          obtain ⟨qs,hit⟩ := existsValue
          have added := (ThorFrontPackage.image queries qs).mpr ⟨e,mem,hit⟩
          exact ⟨qs,hit,fun q m => (stays _).mpr (.inl (List.mem_flatten.mpr ⟨_,added,m⟩))⟩

theorem closure (h : Walked w f root s) (finished : s.pending = []) :
    (∀ q, q ∈ s.visited ↔ Path w f root q) ∧ (∀ e, e ∈ s.sources ↔ From w f root e) := by
  have ok := invariant h
  have seen {q} (k : pendingOrSeen s q) : q ∈ s.visited := by
    simpa [pendingOrSeen,finished] using k
  have all {q} (path : Path w f root q) : q ∈ s.visited := by
    induction path with
    | start => exact seen ok.entry
    | edge _ read inFile parsed child ih =>
      obtain ⟨es,loaded,member⟩ := ok.loaded _ ih
      rw [read] at loaded
      cases loaded
      obtain ⟨qs,hit,added⟩ := ok.followed _ (member inFile)
      rw [parsed] at hit
      cases hit
      exact seen (added _ child)
  refine ⟨fun q => ⟨fun k => ok.reachable q (.inr k),all⟩,fun e => ⟨ok.fromRoot e,?_⟩⟩
  rintro ⟨q,es,path,read,mem⟩
  obtain ⟨_,loaded,sub⟩ := ok.loaded q (all path)
  rw [read] at loaded
  cases loaded
  exact sub mem

-- No need to trust the package enumeration in an implementation or
-- even in a submitted certificate. Test membership against a path from
-- the original request, a file read and an independently decoded tree.
def Listed (p : Platform) (x : Input) (ts : Syntax.Trees) :=
  ∃ src img, run (effective x) (Origins.prepare p (Origins.request x)) = some src ∧
    Syntax.config p x src = some img ∧
    let deps := Imports.queue (Imports.library p src.root) img
    (∀ q, Path (effective x) deps src.root q → ∃ es, run (effective x) (files q) = some es) ∧
    (∀ e, From (effective x) deps src.root e → ∃ result, Syntax.file img e = some result) ∧
    ∀ e packet, (e,packet) ∈ ts ↔
      From (effective x) deps src.root e ∧ Syntax.file img e = some (some (e,packet))

theorem listed {p x ts} (h : Syntax.Project p x ts) : Listed p x ts := by
  obtain ⟨src,img,q,prep,config,walk,stop,parsed⟩ := h
  obtain ⟨keys,entries⟩ := closure walk stop
  refine ⟨src,img,prep,config,?_,?_,?_⟩
  · intro k path
    obtain ⟨es,read,_⟩ := (invariant walk).loaded k ((keys k).mpr path)
    exact ⟨es,read⟩
  · intro e here
    have result := Syntax.noMissing parsed ((entries e).mpr here)
    exact result
  · intro e packet
    rw [← entries]
    exact Syntax.members parsed (e,packet)

theorem source {spec cpu} (full : Statement.Full spec cpu) {a x program}
    (ok : Statement.admitted spec a x)
    (read : Origins.classify spec.thor a.platform x = .accepts program) :
    ∃ src ts, run (effective x) (Origins.prepare a.platform (Origins.request x)) = some src ∧
      Listed a.platform x ts ∧
      run (effective x) (spec.thor a.platform src (.complete ts)) = some (.accepts program) ∧
      (∀ other, Syntax.Project a.platform x other → other = ts) ∧
      ∀ e packet, (e,packet) ∈ ts →
        (Origins.originals spec.thor a.platform x).lookup (Origins.key e.dir e.name) = some e.raw ∧
        ThorFrontResolve.valid e.raw (ThorFrontResolve.rows packet.input) := by
  obtain ⟨src,ts,project,prepared,answer⟩ := Statement.interpreted full ok read
  exact ⟨src,ts,prepared,listed project.1,answer,fun _ h => Syntax.unique h project.1,project.2.2⟩

end Production.Reach

namespace Production.Statement
open PartC
set_option autoImplicit false

-- Conversely, evaluating the completed source view determines the
-- source judgment. No success, status or action by a compiler is needed.
theorem fromTree {rules p x input ts answer}
    (prep : ThorShipReads.run (Physical.effective x)
      (Origins.prepare p (Origins.request x)) = some input)
    (formed : Syntax.Project p x ts)
    (seen : ThorShipReads.run (Physical.effective x)
      ((rules : Origins.Source) p input (.complete ts)) = some answer) :
    Origins.classify rules p x = answer := by
  obtain ⟨n,project⟩ := Syntax.completed formed prep
  have result : ThorShipReads.run (Physical.effective x)
      (Origins.job rules p (Origins.request x) n) = some (input.settings p,answer) := by
    rw [Origins.job,ThorShipReads.chain,prep,Option.bind_some,ThorShipReads.chain,
      project,Option.bind_some,ThorShipReads.chain,seen]
    rfl
  rw [← ThorShipReads.agreement] at result
  obtain ⟨⟨res,log⟩,hit,eq⟩ := Option.map_eq_some_iff.mp result
  change res = (input.settings p,answer) at eq
  subst res
  have observation : Origins.observe rules p x = some ((input.settings p,answer),log) :=
    Origins.finite.mpr ⟨n,hit⟩
  simp [Origins.classify,observation]

theorem acceptedIff {spec cpu a x src}
    (full : Full spec cpu) (ready : admitted spec a x) :
    Origins.classify spec.thor a.platform x = .accepts src ↔
    ∃ input ts, ThorShipReads.run (Physical.effective x)
      (Origins.prepare a.platform (Origins.request x)) = some input ∧
      Syntax.Project a.platform x ts ∧
      ThorShipReads.run (Physical.effective x) (spec.thor a.platform input (.complete ts)) =
        some (.accepts src) := by
  constructor
  · intro read
    obtain ⟨input,ts,parsed,taken,answer⟩ := interpreted full ready read
    exact ⟨input,ts,taken,parsed.1,answer⟩
  · rintro ⟨_,_,taken,parsed,answer⟩
    exact fromTree taken parsed answer

end Production.Statement

namespace Production.Statement
open PartC
open ThorShipReads (run)
set_option autoImplicit false

-- The only inputs are the original project and the language. This
-- holds before there is a compiler, a successful route or any target.
theorem localLaw {s : Origins.Specification} {p x ts ps src}
    (parsed : Syntax.Project p x ts) (sheets : Locals.pages ts = some ps)
    (read : Origins.classify s.thor p x = .accepts src) :
    ∃ input, ThorShipReads.run (Physical.effective x) (Origins.prepare p (Origins.request x)) =
      some input ∧ ThorShipReads.run (Physical.effective x) (s.laws.analyze p input ps) =
      some (.accepts src) ∧ ∀ page ∈ ps, ∀ wr ∈ Locals.writes page, wr.immutable = false := by
  unfold Origins.classify at read
  split at read
  · rename_i obs
    cases read
    obtain ⟨input,prep,_,_,_,n,view,seen,judgment⟩ := Origins.readInput obs
    obtain ⟨k,ready⟩ := Syntax.completed parsed prep
    have actual := Search.runs (Syntax.grows p input n (n+k) (by omega)) seen
    have complete := Search.runs (Syntax.grows p input k (n+k) (by omega)) ready
    rw [complete] at actual
    cases actual
    obtain ⟨other,ok,answer,_⟩ := Locals.complete.mp judgment
    cases Option.some.inj (sheets.symm.trans ok)
    exact ⟨input,prep,answer,fun _ file _ write => Locals.noFrozen judgment sheets file write⟩
  · contradiction

-- Together with totality, a protected direct assignment requires
-- source rejection. The body checking other rules may fail first.
theorem immutable {s : Origins.Specification} {p x ts ps page wr}
    (total : Coherent s.contract) (ok : s.resources p x)
    (parsed : Syntax.Project p x ts) (sheets : Locals.pages ts = some ps)
    (file : page ∈ ps) (write : wr ∈ Locals.writes page) (fixed : wr.immutable) :
    s.contract.raw.rejects p x := by
  rcases totalReading total ok with accepts|rejects
  · change (Origins.classify s.thor p x).accepted at accepts
    cases read : Origins.classify s.thor p x <;> rw [read] at accepts <;> try contradiction
    obtain ⟨_,_,_,free⟩ := localLaw parsed sheets read
    exact Bool.noConfusion (fixed.symm.trans (free _ file _ write))
  · exact rejects

-- On every eligible pass through the compiler, the *same* assignment
-- uses this slot and no other one. Reuse the unique project rather than
-- allowing the route to present an unrelated syntax tree.
theorem resolved {p : Scaffold.Parts} (g : Work.Goals p) {a x r ts ps page wr src}
    (ok : (Scaffold.implementation p).allowed a x)
    (read : Origins.classify p.spec.thor a.platform x = .accepts src)
    (actualRun : actual (Scaffold.implementation p) a x r)
    (parsed : Syntax.Project a.platform x ts) (sheets : Locals.pages ts = some ps)
    (file : page ∈ ps) (write : wr ∈ Locals.writes page) :
    wr.immutable = false ∧
    (∃ b ∈ r.checked.bindings, b.useSite = wr.occurrence ∧ b.declaration = wr.slot) ∧
    ∀ b ∈ r.checked.bindings, b.useSite = wr.occurrence → b.declaration = wr.slot := by
  have valid : p.contract.raw.valid a.platform x := by
    change (Origins.classify p.spec.thor a.platform x).accepted
    rw [read]
    trivial
  obtain ⟨packets,_,recorded,_⟩ := g.selection a x r ok valid actualRun
  have produced := Inventory.sourceProject (d := p.driver) actualRun.1 packets
  cases Syntax.unique produced parsed
  obtain ⟨_,_,_,free⟩ := localLaw parsed sheets read
  exact ⟨free _ file _ write,Locals.selects recorded sheets file write⟩

end Production.Statement

namespace Production.Statement
open PartC
set_option autoImplicit false

variable {s : Origins.Specification} {cpu : Native.Processor}
variable {a : Attempt} {x : Input} {src : Program}

-- Derive admission as well as source acceptance. There is no premise
-- about the compiler succeeding, deciding to support a particular source
-- form or offering an adequate proof-search bound.
theorem required {input ts ps trace rt}
    (start : Scope.Entry s.equipment a.platform x input) (fair : Schedule.allowed a)
    (parsed : Syntax.Project a.platform x ts) (position : Locals.pages ts = some ps)
    (ran : Host.Accepted (Physical.effective x) (s.laws.start a.platform input ps) trace rt) :
    admitted s a x ∧ Origins.classify s.thor a.platform x = .accepts (rt.program trace) := by
  have evaluated : ThorShipReads.run (Physical.effective x)
      (Host.analyze (s.laws.start a.platform input ps)) = some (.accepts (rt.program trace)) := by
    rw [Host.returns]
    simpa only [List.nil_append] using Host.replay ran []
  refine ⟨⟨Scope.terminal start parsed position evaluated,fair⟩,
    fromTree start.1 parsed ?_⟩
  simp only [Origins.Specification.thor,Locals.judge,position]
  exact evaluated

theorem exactHost {input ts ps trace rt} (full : Full s cpu)
    (start : Scope.Entry s.equipment a.platform x input) (fair : Schedule.allowed a)
    (emit : generation x) (parsed : Syntax.Project a.platform x ts)
    (position : Locals.pages ts = some ps)
    (ran : Host.Accepted (Physical.effective x) (s.laws.start a.platform input ps) trace rt) :
    ∃ y dst, run cpu a x = .done y ∧ y.hostTrace = trace ∧ generationOnly y ∧
      ReadsAtExit s cpu a x y (some dst) ∧ Execution.Same (rt.program trace) dst y := by
  obtain ⟨allowed,yes⟩ := required (s := s) start fair parsed position ran
  obtain ⟨y,dst,done,only,read,same⟩ := full.generation a x _ allowed emit yes
  exact ⟨y,dst,done,same.host,only,read,same⟩

-- Conversely, a valid reading cannot merely postulate a list of
-- compile-time effects. It comes with a derivation of exactly that list.
theorem hostOrigin (full : Full s cpu) (ok : admitted s a x)
    (read : Origins.classify s.thor a.platform x = .accepts src) :
    ∃ input ts ps es rt,
      ThorShipReads.run (Physical.effective x) (Origins.prepare a.platform (Origins.request x)) =
        some input ∧ Syntax.Project a.platform x ts ∧ Locals.pages ts = some ps ∧
      Host.Accepted (Physical.effective x) (s.laws.start a.platform input ps) es rt ∧
      src = rt.program es := by
  obtain ⟨input,ts,project,prep,done⟩ := interpreted full ok read
  obtain ⟨ps,index,_,_⟩ := Locals.complete.mp done
  simp only [Origins.Specification.thor,Locals.judge,index] at done
  obtain ⟨es,rt,steps,eq⟩ := Host.trace (Host.returns.mp done)
  exact ⟨input,ts,ps,es,rt,prep,project.1,index,steps,by simpa only [List.nil_append] using eq⟩

-- A selected direct write and its original slot are a specific cause
-- even before proving consistency, running Thor or inspecting the image.
theorem originalWrite {input ts ps page wr}
    (start : Scope.Entry s.equipment a.platform x input) (fair : Schedule.allowed a)
    (parsed : Syntax.Project a.platform x ts) (position : Locals.pages ts = some ps)
    (file : page ∈ ps) (write : wr ∈ Locals.writes page) (fixed : wr.immutable) :
    admitted s a x ∧ Locals.cause wr ∈ (Origins.classify s.thor a.platform x).errors := by
  obtain ⟨c,cs,decision,found⟩ :=
    Locals.refuses position file write fixed s.laws a.platform input (Physical.effective x)
  have classify := fromTree (rules := s.thor) start.1 parsed decision
  refine ⟨⟨Scope.mandatory start parsed position file write fixed,fair⟩,?_⟩
  rw [classify]
  exact found

end Production.Statement

namespace Production.Statement
open PartC
set_option autoImplicit false

-- Neither source acceptance nor an independently selected location is
-- a premise. A sole protected assignment forces the checked invocation
-- to fail at that occurrence with the actual slot as the related site.
theorem soleWrite {s : Origins.Specification} {cpu : Native.Processor} {a : Attempt}
    {x : Input} {input ts ps} {wr : Locals.Write}
    (full : Full s cpu)
    (start : Scope.Entry s.equipment a.platform x input) (fair : Schedule.allowed a)
    (parsed : Syntax.Project a.platform x ts) (position : Locals.pages ts = some ps)
    (only : Locals.errors ps = [Locals.cause wr]) :
    ∃ ds n, run cpu a (if x.argv.head? = some "transpile" then paired x else x) = .refused ds ∧
      n ∈ ds ∧ Origins.Original x n.primary ∧ n.primary = wr.occurrence ∧
      n.related = [wr.slot] ∧ n.rule = "binding-immutable" := by
  have decision := Locals.refusal only s.laws a.platform input (Physical.effective x)
  have scope : admitted s a x := ⟨Scope.terminal start parsed position decision,fair⟩
  have read : Origins.classify s.thor a.platform x = .rejects (Locals.cause wr) [] := by
    apply fromTree start.1 parsed
    simp only [Origins.Specification.thor,Locals.judge,position]
    exact decision
  have bad : s.contract.raw.rejects a.platform x := by
    change (Origins.classify s.thor a.platform x).errors ≠ []
    rw [read]
    simp [Reading.errors]
  obtain ⟨checked,ds,n,h,actual,mem,site,reason⟩ := actualError full scope bad
  subst checked
  rw [read] at reason
  have why : cause n = Locals.cause wr := List.mem_singleton.mp reason
  exact ⟨ds,n,actual,mem,site,congrArg Cause.location why,congrArg Cause.related why,
    congrArg Cause.rule why⟩

end Production.Statement
