import P3StationCut

/- Interpret every entry, including retries and failed processes, in the
   terminal execution of the reviewed binary. The caller need not provide
   an accepted output, a positive verdict or a particular retry policy. -/
namespace Production.Standard.Provision.Process.Driver
open PartC Native
open ThorShipCall (Call)
set_option autoImplicit false
set_option maxHeartbeats 1600000

def context (a : Attempt) (x : Input) (i : Nat) (files : Tree) : Context :=
  ⟨a.platform,x.cwd,i,some files⟩

def readBack (s : Station) (a : Attempt) (x : Input) (i : Nat) (c : Call) (files : Tree) :=
  result s.compiler (context a x i files) c files

def linkEvent (c : Call) (reply : Option Return) :=
  (reply.bind (Return.product c)).map Native.Event.linked

-- The two transitions are adjacent. In particular a failed lookup or
-- silent retry cannot be dropped from the numbering used afterwards.
def Used (s : Station) (a : Attempt) (x : Input) (i : Nat) (c : Call) (files : Tree)
    (log : Native.Record) (code : Int) (answer : Answer Target) (reply : Option Return) :=
  let k := s.site.kernel
  let ctx := context a x i files
  ∃ artifact last out middle session state resume,
    s.rust (kit a.platform) Revision.sources buildArgs = some artifact ∧
    Prefix k.host.direct (k.host.direct.start (initial Revision.sources a x artifact.bytes))
      (empty x) (.running (.user ctx state) session : Point s) middle ∧
    middle.launches.length = i ∧ middle.selected.map Prod.fst = some files ∧
    s.step state = .invoke c resume ∧
    k.instruction (.running (.user ctx state) session) =
      .next (some (.invoke c)) (.running (.done ctx files c resume) session) ∧
    reply = readBack s a x i c files ∧
    k.instruction (.running (.done ctx files c resume) session) =
      .next (linkEvent c reply) (.running (.user ctx.after (resume reply)) session) ∧
    Prefix k.host.direct (.running (.user ctx.after (resume reply)) session : Point s)
      (observe (record middle (.invoke c)) (linkEvent c reply)) last log ∧
    k.instruction last = .exit code out ∧ finalize log code out = answer

variable {s : Station} {a : Attempt} {x : Input} {log : Native.Record} {n : Int}
    {ans : Answer Target} {i : Nat} {c : Call} {files : Tree}

theorem history (exit : Client.Exit s.site.direct.processor a x ans log n)
    (hit : log.launches[i]? = some (c,files)) :
    Used s a x i c files log n ans (readBack s a x i c files) := by
  obtain ⟨bin,last,out,built,path,stop,verdict⟩ := exit
  change (s.rust (kit a.platform) Revision.sources buildArgs).map Artifact.bytes = some bin at built
  obtain ⟨artifact,compiled,rfl⟩ := Option.map_eq_some_iff.mp built
  rcases nthCut path hit with old | ⟨u,v,middle,left,tick,idx,sel,right⟩
  · simp [empty] at old
  change Point s at u v
  obtain ⟨q,session,next,rfl,rfl,seen⟩ := dispatch (k := s.site.kernel) tick
  change Mode s.State at q next
  change drive s.compiler s.step q = .advance (some (.invoke c)) next at seen
  obtain ⟨ctx,state,tree,resume,rfl,cmd,snap,rfl⟩ := launched seen
  let j := initial Revision.sources a x artifact.bytes
  have init : Sync s j (empty x) (s.site.kernel.host.direct.start j) := rfl
  have aligned : ctx = atLog j middle := follows (s := s) left init
  have here : ctx = context a x i files := by rw [aligned,idx]; simp [atLog,sel,context,j,initial]
  have same : tree = files := Option.some.inj (snap.symm.trans (by rw [here]; rfl))
  clear aligned
  subst tree ctx
  have answered : s.site.kernel.instruction
      (.running (.done (context a x i files) files c resume) session) =
      .next (linkEvent c (readBack s a x i c files))
        (.running (.user (context a x i files).after (resume (readBack s a x i c files))) session) := by
    change project (k := s.site.kernel) session
      (.advance (((readBack s a x i c files).bind (Return.product c)).map Action.linked)
        (.user (context a x i files).after (resume (readBack s a x i c files)))) = _
    simp [project,linkEvent,Option.map_map,Function.comp_def,Action.event]
  exact ⟨artifact,last,out,middle,session,state,resume,compiled,left,idx.symm,sel,cmd,
    tick,rfl,answered,consumed right stop answered,stop,verdict⟩

theorem finalLog {y : Target} {out} (ok : finalize log n out = .done y) :
    y.launches = log.launches ∧ y.command = log.launches.getLast?.map Prod.fst := by
  cases res : Native.answer log n <;> simp only [finalize,res] at ok <;> try contradiction
  rename_i target
  have same : target = y := by
    split at ok
    · split at ok <;> cases ok
      rfl
    exact Answer.done.inj ok
  subst target
  unfold Native.answer at res
  split at res <;> try contradiction
  split at res
  · split at res <;> contradiction
  · split at res <;> try contradiction
    cases res
    exact ⟨rfl,rfl⟩

theorem replay {y : Target} (exit : Client.Exit s.site.direct.processor a x (.done y) log n)
    (hit : y.launches[i]? = some (c,files)) :
    Used s a x i c files log n (.done y) (readBack s a x i c files) := by
  have copy := exit
  obtain ⟨_,_,_,_,_,_,done⟩ := copy
  rw [(finalLog done).1] at hit
  exact history exit hit

end Production.Standard.Provision.Process.Driver
