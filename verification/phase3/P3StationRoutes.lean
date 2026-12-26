import P3StationLedger

/- The clean and ordinary results need not use the same output path or
   cache layout. Every request in either history still has to be accounted
   for. Only equal physical requests justify transferring a response. -/
namespace Production.Standard.Provision.Process.Driver
open PartC Native Scaffold Publication Publication.Mirror Publication.Mirror.Envelope
open Delivery (sender)
open ThorShipCall (Call)
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {p : Parts} {s : Station} {f : Front} {x : Input} {a b : Attempt}
  {cmd : Argv.Command} {i : Nat} {c : Call} {files : Tree} {r : Route}

theorem fromInput {binder m}
    (binds : p.resolve = Inspection.resolve binder)
    (makes : p.translate = compile (attach m))
    (prints : p.assets = Resources.assets)
    (sends : p.backend = Delivery.Routing.Flags.bind (Delivery.Child.integration (s.services f)))
    (path : Production.actual (implementation p) b x r)
    (parsed : Argv.parse x.argv = some cmd)
    (plain : cmd.action ∈ [ThorShipPlan.Action.build,.run,.vet]) :
    Accounts s f b x r.delivered.launches := by
  obtain ⟨src,out,_,original,cwd,_,_,flags,_,sent,_⟩ := connected binds makes prints sends path
  cases Option.some.inj (parsed.symm.trans original)
  have regular : src.command.action ≠ .transpile := by intro eq; simp [eq] at plain
  have done : execute (sender p.backend) b r.emitted = .done r.delivered := path.2.2.2.2
  rw [sends] at done
  rcases Delivery.Child.checked done with gen | ⟨first,steps⟩
  · simp only [Delivery.Routing.Sent,regular,ite_false] at sent
    obtain ⟨_,_,someCall,_⟩ := sent
    rw [gen.1] at someCall
    contradiction
  apply accounted steps rfl (image := ⟨Start.root out.entry,src.settings b.platform,src.command.action⟩)
  · rw [flags,Delivery.Routing.recover out.entry _ src.command.action rfl]
  · exact cwd.symm
  · intro i cmd tree hit; simp at hit

def Every (s : Station) (a : Attempt) (x : Input) (y : Target)
    (log : Native.Record) (status : Int) :=
  ∀ i c files, y.launches[i]? = some (c,files) →
    Used s a x i c files log status (.done y) (readBack s a x i c files)

theorem common {y : Target} {log : Native.Record} {n : Int}
    (platform : b.platform = a.platform)
    (clean : Accounts s f b x r.delivered.launches) (warm : Every s a x y log n)
    (inClean : r.delivered.launches[i]? = some (c,files))
    (inWarm : y.launches[i]? = some (c,files)) :
    ∃ bundle why reply, files = bundle.files ++ bundle.resources ∧
      Used s a x i c files log n (.done y) (some reply) ∧
      Delivery.Child.Reason (s.services f) b i c bundle reply.capture why := by
  obtain ⟨bundle,why,reply,body,hit,cause⟩ := clean i c files inClean
  have same : readBack s b x i c files = readBack s a x i c files := by
    simp [readBack,context,platform]
  rw [same] at hit
  have seen := warm i c files inWarm
  rw [hit] at seen
  exact ⟨_,_,_,body,seen,cause⟩

-- The cache relation preserves meaning, and does not have to preserve
-- launch count or intermediate snapshots. Retain that exact distinction.
theorem ordinary {binder m}
    (binds : p.resolve = Inspection.resolve binder)
    (makes : p.translate = compile (attach m))
    (prints : p.assets = Resources.assets)
    (sends : p.backend = Delivery.Routing.Flags.bind (Delivery.Child.integration (s.services f)))
    (machine : p.machine = s.tools.processor)
    (facts : Cases (implementation p) (inductionPlan p))
    (admitted : (implementation p).allowed a x)
    (valid : (implementation p).source.valid a.platform x)
    (parsed : Argv.parse x.argv = some cmd)
    (plain : cmd.action ∈ [ThorShipPlan.Action.build,.run,.vet]) :
    ∃ b r y log n, b.platform = a.platform ∧ b.past = [] ∧
      Production.actual (implementation p) b x r ∧ Accounts s f b x r.delivered.launches ∧
      Client.Exit s.site.direct.processor a x (.done y) log n ∧ Every s a x y log n ∧
      Preserves (implementation p).odin (implementation p).odin a.platform r.delivered y ∧
      Preserves (implementation p).source (implementation p).odin a.platform x y := by
  obtain ⟨b,route,y,env,_,empty,path,_,ran,linked,correct⟩ := ordinaryRoute facts admitted valid
  change Native.evaluate p.machine Revision.sources a x = .done y at ran
  rw [machine] at ran
  obtain ⟨log,n,exit⟩ := Client.observed ran
  have direct := eraseExit (h := s.site.kernel.host) exit
  exact ⟨b,route,y,log,n,env,empty,path,fromInput binds makes prints sends path parsed plain,
    direct,fun _ _ _ hit => replay direct hit,linked,correct⟩

end Production.Standard.Provision.Process.Driver
