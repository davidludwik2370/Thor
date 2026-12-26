import P3StationProofs
import P3ProcessDelivery

/- Publication and handoff need an actual successful compiler response
   in the same execution. The proof uses the direct processor, so the
   observer cannot provide this response for the program. -/
namespace Production.Standard.Provision.Process.Driver
open PartC Native
set_option autoImplicit false

variable {img : Binary} {before after : Native.Record} {s : Station}

theorem produced {op} (stored : (observe before op).product = some img) :
    before.product = some img ∨ op = some (.linked img) := by
  cases op with
  | none => exact .inl stored
  | some a =>
    cases a <;> simp [observe,record] at stored ⊢ <;> try assumption
    · split at stored <;> simp at stored <;> assumption
    · exact .inr stored.2

theorem productCut {cpu : Processor} {q t : cpu.State} (path : Prefix cpu q before t after)
    (stored : after.product = some img) :
    before.product = some img ∨ ∃ u v middle, Prefix cpu q before u middle ∧
      cpu.step u = .next (some (.linked img)) v ∧
      Prefix cpu v (record middle (.linked img)) t after := by
  induction path with
  | here => exact .inl stored
  | query tick _ ih =>
    rcases ih stored with earlier | ⟨u,v,middle,path,hit,rest⟩
    · exact .inl earlier
    · exact .inr ⟨u,v,middle,.query tick path,hit,rest⟩
  | step tick tail ih =>
    rcases ih stored with earlier | ⟨u,v,middle,path,hit,rest⟩
    · rcases produced earlier with old | rfl
      · exact .inl old
      exact .inr ⟨_,_,_,.here _ _,tick,tail⟩
    · exact .inr ⟨u,v,middle,.step tick path,hit,rest⟩

theorem projection {k : Kernel} {first last : Cursor k}
    (tick : k.instruction first = .next (some (.linked img)) last) :
    ∃ q u next, first = .running q u ∧ last = .running next u ∧
      k.step q = .advance (some (.linked img)) next := by
  cases first with
  | waiting => contradiction
  | running q u =>
    change project u (k.step q) = _ at tick
    cases eq : k.step q <;> rw [eq] at tick <;> simp only [project] at tick <;> try contradiction
    · rename_i op next
      cases op with
      | none => cases tick
      | some a =>
        cases a <;> cases tick
        exact ⟨_,_,_,rfl,rfl,eq⟩
    · rename_i m next
      cases h : account u m with
      | none => rw [h] at tick; cases tick
      | some pair =>
        obtain ⟨_,v⟩ := pair
        rw [h] at tick
        cases v <;> cases tick
    · split at tick <;> cases tick
    · split at tick <;> cases tick

def PhysicalBuild (s : Station) (f : Front) (a : Attempt) (x : Input) (artifact : Artifact)
    (last : Cursor s.site.kernel) (log : Native.Record) (img : Binary) :=
  ∃ ctx files call resume session middle exe reply,
    Prefix s.site.kernel.host.direct (.running (s.site.kernel.start (initial Revision.sources a x artifact.bytes)) none : Cursor s.site.kernel)
      (empty x) (.running (Mode.done ctx files call resume) session : Cursor s.site.kernel) middle ∧
    binary ctx.platform call.1 = some exe ∧
    s.compiler exe ctx.platform ctx.index ctx.cwd call files = some reply ∧
    (s.services f).launch exe ctx.platform ctx.index ctx.cwd call files = some reply.capture ∧
    call.2.1.head? = some "build" ∧ reply.status = .exit 0 ∧ reply.timedOut = false ∧
    reply.oversized = false ∧ reply.product call = some img ∧
    Prefix s.site.kernel.host.direct
      (.running (Mode.user ctx.after (resume (some reply))) session : Cursor s.site.kernel)
      (record middle (.linked img)) last log

theorem actual (f : Front) {a : Attempt} {x : Input} {ans n}
    (exit : Client.Exit s.site.direct.processor a x ans after n) (stored : after.product = some img) :
    ∃ artifact last out, s.rust (kit a.platform) Revision.sources buildArgs = some artifact ∧
      PhysicalBuild s f a x artifact last after img ∧
      s.site.kernel.instruction last = .exit n out ∧ finalize after n out = ans := by
  obtain ⟨bin,last,out,built,path,stop,outcome⟩ := exit
  change (s.rust (kit a.platform) Revision.sources buildArgs).map Artifact.bytes = some bin at built
  obtain ⟨artifact,compiled,rfl⟩ := Option.map_eq_some_iff.mp built
  rcases productCut path stored with prior | ⟨u,v,middle,left,tick,right⟩
  · simp [empty] at prior
  change Cursor s.site.kernel at u v
  obtain ⟨q,session,next,rfl,rfl,seen⟩ := projection (k := s.site.kernel) tick
  change Mode s.State at q next
  change drive s.compiler s.step q = .advance (some (.linked img)) next at seen
  obtain ⟨ctx,files,call,resume,reply,exe,rfl,h,_,_,ran,prod,rfl⟩ := linked seen
  obtain ⟨verb,ok,clock,size,_⟩ := onlyBuild prod
  exact ⟨artifact,last,out,compiled,
    ⟨ctx,files,call,resume,session,middle,exe,reply,left,h,ran,
      by simp [Station.services,adapter,ran],verb,ok,clock,size,prod,right⟩,stop,outcome⟩

-- These use the six ordinary duties, without assuming full translation,
-- standalone generation or edit correctness.
theorem issued (f : Front) {a : Attempt} {x : Input} {opt : Options}
    {b : Behavior} {c : Argv.Command} (duties : Primary.Tasks s.tools)
    (fair : Schedule.Fair a.choices) (known : Settled s.site a x opt b)
    (cmd : Client.Request x c .build ∨ Client.Request x c .run) :
    ∃ y log img artifact last,
      Client.Exit s.site.direct.processor a x (.done y) log 0 ∧
      (log.published = [img] ∨ log.children = [⟨img,x.cwd,c.arguments,x.stdin,true,true⟩]) ∧
      s.rust (kit a.platform) Revision.sources buildArgs = some artifact ∧
      PhysicalBuild s f a x artifact last log img := by
  rcases cmd with build | call
  · obtain ⟨y,log,img,exit,published,stored,_⟩ := built duties fair known build
    obtain ⟨art,q,_,compiled,found,_⟩ := actual (s := s) f exit stored
    exact ⟨y,log,img,art,q,exit,.inl published,compiled,found⟩
  · obtain ⟨y,log,img,_,_,exit,spawned,stored,_⟩ := run duties fair known call
    obtain ⟨art,q,_,compiled,found,_⟩ := actual (s := s) f exit stored
    exact ⟨y,log,img,art,q,exit,.inr spawned,compiled,found⟩

end Production.Standard.Provision.Process.Driver
