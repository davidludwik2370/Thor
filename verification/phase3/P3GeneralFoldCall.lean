import P3GeneralFoldFootprint
import P3GeneralCandidates
import P3GeneralServiceCall

namespace Production.Standard.General.Source.Sequence.Fold
open PartC Application Application.Callable
set_option autoImplicit false

-- The table is the one used by ordinary calls. The source supplies the
-- resolved built-in representations, instantiated procedures and effect
-- graph. A host job never accepts a separate replacement implementation.
structure Context where
  source : Retained
  tags : TypeTokens
  program : Functions.Program
  definitions : Summarizes source program
  host : String × String

-- Overload inference, contract field paths and host transfer all use
-- the same resolved layout for each nominal specialization.
def Context.types (c : Context) := c.source.layout.types

def project (c : Context) := c.source.project

-- Captured static substitutions are already in the specialization key.
-- Caller metadata (when present) is an ordinary placed argument.
def inputs (a : Operands) (k : Callee) : Operands :=
  {a with captures := a.captures ++
    (k.2.filter (!fromParent ·)).map (fun p => some p.2)}

-- A malformed or unavailable argument pack is never executed. Keeping
-- the process total lets an optional runtime call use the same job rule.
def start (c : Context) (site : Site) (a : Operands) (k : Callee) :
    Flow.Config (project c).machine :=
  match supplied a.args, supplied (inputs a k).captures with
  | some vs, some cs => Control.config (project c) (Authority.enter a.store (vs ++ cs))
      (.call k site vs) [] 0
  | _, _ => Control.config (project c) (Authority.enter a.store [])
      (.action (.stop (.failed "unavailable static argument"))) [] 0

-- The choices are parameters of the source computation. Ranging over
-- them prevents one successful path from settling a nondeterministic job.
def launch (c : Context) (site : Site) (a : Operands) (k : Callee)
    (choices : Nat → Nat) : Host.Process :=
  let m := (project c).machine
  ⟨Flow.Config m,start c site a k,fun i q =>
    match Flow.perform m q.1 (m.next q.2 (choices i)) with
    | .inl reason => .halt reason q.1.shared
    | .inr e => if Flow.passes q.1 e.access then .advance e.out e.after
        else .halt (.failed "invalid host access") q.1.shared⟩

def ResultShape (types : Layouts) (h : Header) (s : Storage) :=
  match h.outputs with
  | [r] => ∃ raw, Transfer types .result r.type raw ∧ s = atCall h.convention raw
  | _ => s = Storage.localOnly

structure Request extends Ranking.Group where
  atUse : Site
  demand : Use
  target : Option Choices.Target
  check : Choices.Check
  typing : Callee → TypeInputs
  placed : Operands
  choices : Nat → Nat

def Request.candidates (r : Request) :=
  Choices.candidates r.target r.check r.atUse r.syntaxAtCall r.spread

noncomputable def facts (c : Context) (cfg : Config) (r : Request) (s : Storage)
    (k : Callee) : Inputs := by
  classical
  let u := r.demand
  exact ⟨u.inside cfg && decide (Known (inputs r.placed k)) &&
      decide (inputTypes c.types (r.declaration k).runtime),u.target == c.host,
    portable u.constant s,s == .fixed⟩

-- Eligibility is common to success and diagnostics. Bad or missing
-- ranking evidence cannot be used to manufacture an ambiguity.
structure Eligible (c : Context) (r : Request) (ps : List Conditions.Proposal) : Prop where
  complete : r.candidates = some ps
  ranked : Ranking.Ranked c.tags c.types r.toGroup ps
  typed : ∀ p ∈ ps, Instantiates c.tags (r.declaration p.header.key)
    (r.view p.header.key).call (r.typing p.header.key) p

noncomputable def admitted (c : Context) (r : Request) : Option (List Conditions.Proposal) := by
  classical
  exact r.candidates.filter (fun ps => decide (Eligible c r ps))

theorem admission {c r ps} : admitted c r = some ps ↔ Eligible c r ps := by
  classical
  simp only [admitted,Option.filter_eq_some_iff,decide_eq_true_eq]
  exact ⟨And.right,fun ready => ⟨ready.complete,ready⟩⟩

noncomputable def site (c : Context) (cfg : Config) (r : Request) (s : Storage) : Static.SiteInfo :=
  ⟨r.atUse,r.demand.need,c.program,admitted c r,facts c cfg r s,
    fun k => launch c r.atUse r.placed k r.choices⟩

structure Selected (c : Context) (r : Request) (h : Header) (s : Storage) : Prop where
  resolution : ∃ ps, Eligible c r ps ∧ Conditions.select c.program.head ps = some ⟨h,some h.key⟩
  routed : Variadic.supplies (r.declaration h.key) r.syntaxAtCall (r.view h.key) r.atUse r.placed
  entry : Known (inputs r.placed h.key) → Admits c.program h.key (start c r.atUse r.placed h.key)
  classified : ∀ f ∈ h.inputs, ∃ storage, Transfer c.types .input f.param.type storage
  result : ResultShape c.types h s

variable {c : Context} {cfg : Config} {r : Request} {h : Header} {s : Storage}

-- The candidate set is fixed before applying where clauses, defaults
-- or the selected header's effect and staging rules.
theorem bestScore (ok : Selected c r h s) {ps} (complete : r.candidates = some ps) :
    ∀ q ∈ ps, Conditions.allowed q = some true →
      Ranking.score r.toGroup (Ranking.peak r.toGroup ps) q.header.key ≤
        Ranking.score r.toGroup (Ranking.peak r.toGroup ps) h.key := by
  obtain ⟨_,ready,win⟩ := ok.resolution
  cases Option.some.inj (ready.complete.symm.trans complete)
  obtain ⟨p,_,same,_,best⟩ := Ranking.winner ready.ranked win
  change h = p.header at same
  rw [same]
  exact best

-- Determine which signature won before asking for a source body.
-- In particular a native-only service needs no synthetic body.
noncomputable def signatureAt (c : Context) (r : Request) : Option Header :=
  ((admitted c r).bind Conditions.collect).bind pick

theorem selectedAt (ok : Selected c r h s) : signatureAt c r = some h := by
  obtain ⟨ps,ready,win⟩ := ok.resolution
  obtain ⟨cs,collected,chosen⟩ := Option.bind_eq_some_iff.mp win
  obtain ⟨head,got,_,same⟩ := exactly.mp chosen
  have eq : h = head := congrArg Cell.declared same
  simp [signatureAt,admission.mpr ready,collected,got,eq]

theorem visibleAt (win : signatureAt c r = some h) :
    (r.declaration h.key).runtime = h ∧
    ∃ t, r.target = some t ∧ ∃ m ∈ Choices.members t, Choices.accepts h.key m := by
  obtain ⟨cs,done,picked⟩ := Option.bind_eq_some_iff.mp win
  obtain ⟨ps,ready,all⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨candidate,inside,_,same,_,_⟩ := Callable.winner picked
  obtain ⟨p,mem,_,rfl⟩ := (Conditions.eligible all candidate).mp inside
  change p.header = h at same
  obtain ⟨t,present,gather⟩ := Option.bind_eq_some_iff.mp (admission.mp ready).complete
  obtain ⟨m,found,_,accepts⟩ := Choices.original gather p mem
  subst h
  exact ⟨((admission.mp ready).typed p mem).1,t,present,m,found,accepts⟩

theorem visibleWinner (ok : Selected c r h s) :
    ∃ t, r.target = some t ∧ ∃ m ∈ Choices.members t, Choices.accepts h.key m :=
  (visibleAt (selectedAt ok)).2

-- Use the same binding for service dispatch. Library.ordinary takes
-- precedence when this specialization has a source form.
theorem installedWinner {α} {v : Origin.Vocabulary α} {word decl lookup known}
    {path pkg forms dest} (win : signatureAt c r = some h)
    (named : r.target = some (.named v.environment word decl lookup known))
    (installed : Origin.classify v.environment (.original decl) =
      some (.installed path pkg decl))
    (dispatch : Services.Library.target forms v (.installed path pkg decl) h.key = some dest) :
    Services.Library.selects forms v word h.key dest := by
  obtain ⟨_,t,same,mem⟩ := visibleAt win
  cases Option.some.inj (same.symm.trans named)
  exact ⟨_,_,lookup,installed,Choices.membership.mp mem,dispatch⟩

-- The header used for routing follows from the winning proposal.
-- No second choice of substitution after constraint filtering.
theorem specialized (ok : Selected c r h s) :
    (r.declaration h.key).runtime = h :=
  (visibleAt (selectedAt ok)).1

-- An advertised native summary cannot bypass a retained source body.
theorem serviceOnly {α} {v : Origin.Vocabulary α} {word decl lookup known}
    {path pkg forms op} (win : signatureAt c r = some h)
    (named : r.target = some (.named v.environment word decl lookup known))
    (installed : Origin.classify v.environment (.original decl) =
      some (.installed path pkg decl))
    (dispatch : Services.Library.target forms v (.installed path pkg decl) h.key = some (.inr op)) :
    forms h.key = none ∧ Origin.Meaning v (.named word h.key) op :=
  Services.Library.intrinsic (installedWinner win named installed dispatch)

-- The one route includes caller metadata, defaults and captures.
theorem chosenInputs (ok : Selected c r h s) :
    ∃ f, prepare (r.declaration h.key) (r.view h.key).call = some f ∧
      Routed {f with source := r.syntaxAtCall.printed} r.atUse h r.placed h.key := by
  obtain ⟨f,prepared,routed⟩ := ok.routed
  rw [specialized ok] at routed
  exact ⟨f,prepared,routed⟩

theorem linked (ok : Selected c r h s) :
    ∃ d, Linking.resolve c.source.modules h.key = some d ∧ d.header = h := by
  obtain ⟨_,_,win⟩ := ok.resolution
  obtain ⟨p,_,_,known,same,_⟩ := Conditions.justified win
  have sameHead : h = p.header := congrArg Cell.declared same
  rw [← sameHead,c.definitions.entries] at known
  exact Option.map_eq_some_iff.mp known

theorem selectedJob {α} (ok : Selected c r h s) (off keep : Steps α) (next) :
    Static.compile (site c cfg r s) true off keep next =
      some (.stage (Static.job (site c cfg r s) h) off keep next) := by
  obtain ⟨ps,ready,win⟩ := ok.resolution
  exact Static.builds (ps := ps) (cell := ⟨h,some h.key⟩) (admission.mpr ready) win off keep next

-- Successful execution implies a complete operand graph even when
-- the outer request was optional. There is no post-hoc test of output.
theorem demanded {d}
    (run : policy cfg (Static.job (site c cfg r s) h) = .execute d) :
    r.demand.inside cfg ∧ Known (inputs r.placed h.key) ∧ r.demand.target = c.host ∧
    inputTypes c.types (r.declaration h.key).runtime ∧
    (d = .value → h.outputs.length = 1 ∧
      portable r.demand.constant s) := by
  classical
  simp only [policy,Static.job,site,Staging.schedule,work,facts,Bool.not_true,
    Bool.false_eq_true,ite_false,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at run
  split at run
  · rename_i enough
    obtain ⟨⟨⟨⟨⟨_,⟨inside,known⟩,eligible⟩,_⟩,native⟩,usable⟩,_⟩ := enough
    refine ⟨inside,known,native,eligible,?_⟩
    rintro rfl
    rcases usable with stmt | ⟨⟨arity,can⟩,_⟩
    · simp [stmt] at run
    · exact ⟨arity,can⟩
  · split at run <;> contradiction

theorem startsAt {d} (ok : Selected c r h s)
    (run : policy cfg (Static.job (site c cfg r s) h) = .execute d) :
    ∃ vs cs locals fn,
      supplied r.placed.args = some vs ∧ supplied (inputs r.placed h.key).captures = some cs ∧
      Complete r.placed.store (vs ++ cs) ∧ h.enter vs 0 = some locals ∧
      Linking.resolve c.source.modules h.key = some fn ∧ fn.header = h ∧
      start c r.atUse r.placed h.key =
        Control.config (project c) (Authority.enter r.placed.store (vs ++ cs))
          (.call h.key r.atUse vs) [] 0 ∧
      ((project c).table h.key).map (fun body => body r.atUse vs 0) =
        some (fn.eval r.atUse locals 0) := by
  obtain ⟨vs,cs,args,cap,closed⟩ := (demanded run).2.1
  change supplied r.placed.args = some vs at args
  have len := (History.Origins.position (f := id) args).1
  have same := (Variadic.arity ok.routed).trans len
  rw [specialized ok] at same
  have entered : (h.enter vs 0).isSome := by simp [Linking.Head.enter,same]
  obtain ⟨locals,hit⟩ := Option.isSome_iff_exists.mp entered
  obtain ⟨fn,found,key⟩ := linked ok
  refine ⟨vs,cs,locals,fn,args,cap,closed,hit,found,key,?_,?_⟩
  · simp [start,args,cap]
  · exact Linking.applies found (by rw [key]; exact hit)

-- A call through a value keeps the type of the cell even after any
-- number of assignments. Resolve the implementation, its static inputs
-- and the linked body using the same read. This is an entry rule, not
-- permission to fold a runtime choice of callback.
theorem afterWrites {c : Context} {d : Declaration} {initial final changed call p k}
    (formed : Callable.Formed c.program.permissions c.program.head initial)
    (typed : initial.declared = d.runtime)
    (writes : Writes c.program.permissions c.program.head initial changed final)
    (read : final.target = some k) {a : Operands}
    (placed : pack d call p a.store k = some a)
    (known : Known (inputs a k)) :
    ∃ vs cs locals fn,
      supplied a.args = some vs ∧ supplied (inputs a k).captures = some cs ∧
      Complete a.store (vs ++ cs) ∧
      Linking.resolve c.source.modules k = some fn ∧ fn.header.key = k ∧
      fn.header.enter vs 0 = some locals ∧
      a.captures = captures fn.header.key ∧
      start c p a k = Control.config (project c) (Authority.enter a.store (vs ++ cs))
        (.call k p vs) [] 0 ∧
      ((project c).table k).map (fun body => body p vs 0) =
        some (fn.eval p locals 0) := by
  obtain ⟨vs,cs,args,env,closed⟩ := known
  change supplied a.args = some vs at args
  obtain ⟨h,locals,found,key,entry,_,_,parent⟩ := enteredCallback
    (Callable.retained formed writes) ((sameDeclaration writes).trans typed)
    read (packed.mp placed) args 0
  rw [c.definitions.entries] at found
  obtain ⟨fn,resolved,header⟩ := Option.map_eq_some_iff.mp found
  subst h
  exact ⟨vs,cs,locals,fn,args,env,closed,resolved,key,entry,parent,
    by simp [start,args,env], Linking.applies resolved entry⟩

-- Only a valid advance can add another attempted operation. Halting
-- leaves Process.state at the last state, even on a failed access.
theorem atTick (c : Context) (r : Request) (h : Header) (n : Nat) :
    ∃ trace, Vetting.Reach (fromEntry (start c r.atUse r.placed h.key))
      ((launch c r.atUse r.placed h.key r.choices).state n) trace := by
  let m := (project c).machine
  let job := launch c r.atUse r.placed h.key r.choices
  induction n with
  | zero => exact ⟨[],.start rfl⟩
  | succ n ih =>
    obtain ⟨xs,seen⟩ := ih
    let q : Flow.Config m := job.state n
    have st : job.step n q = match Flow.perform m q.1 (m.next q.2 (r.choices n)) with
      | .inl reason => .halt reason q.1.shared
      | .inr e => if Flow.passes q.1 e.access then .advance e.out e.after
          else .halt (.failed "invalid host access") q.1.shared := rfl
    change ∃ ys, Vetting.Reach (fromEntry (start c r.atUse r.placed h.key)) (job.state (n+1)) ys
    rw [Host.Process.state,st]
    cases tried : Flow.perform m q.1 (m.next q.2 (r.choices n)) with
    | inl => exact ⟨xs,seen⟩
    | inr e =>
      by_cases pass : Flow.passes q.1 e.access
      · simp only [pass,↓reduceIte]
        exact ⟨xs ++ e.site.toList,.next (op := e.access) seen
          ⟨e,⟨r.choices n,tried⟩,rfl,rfl,rfl⟩ (Flow.passesIff.mp pass)⟩
      · simp only [pass]
        exact ⟨xs,seen⟩

theorem beforeReturn {d} (ok : Selected c r h s)
    (run : policy cfg (Static.job (site c cfg r s) h) = .execute d)
    (n : Nat) {e effect}
    (tryStep : Flow.Tried (project c).machine
      ((launch c r.atUse r.placed h.key r.choices).state n) e) :
    ¬Observed (start c r.atUse r.placed h.key).1
      ((launch c r.atUse r.placed h.key r.choices).state n) e effect := by
  obtain ⟨_,hit⟩ := atTick c r h n
  have safety := coversEntry c.definitions (ok.entry (demanded run).2.1)
  exact everyPrefix safety (h := h) (mode := cfg.mode) (debug := cfg.debug)
    (need := r.demand.need) (a := facts c cfg r s h.key) run hit tryStep

end Production.Standard.General.Source.Sequence.Fold








