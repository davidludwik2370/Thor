import P3Envelope

namespace Production.Publication.Mirror.Envelope
open PartC Scaffold Resources Delivery
set_option autoImplicit false

-- All five passes, starting from the real command. There is no hypothesis
-- about the planner having produced the right flags or about any native
-- launch being present in the final log.
def Connected (m : Producer) (api : Routing.Flags.Integration)
    (a : Attempt) (x : Input) (r : Route) :=
  ∃ src out,
    ThorShipReads.run (Physical.effective x)
      (Origins.prepare a.platform (Origins.request x)) = some src ∧
    Argv.parse x.argv = some src.command ∧
    x.cwd = src.cwd ∧
    r.checked.snapshot.flags = Load.invocation x ∧
    execute m a r.checked = .done out ∧
    r.emitted.flags = out.entry.prefix ++ (src.settings a.platform).encode ∧
    r.delivered.settings = r.emitted.flags ∧
    Routing.Sent ⟨Start.root out.entry,src.settings a.platform,src.command.action⟩ r.delivered ∧
    ((Routing.Flags.bind api).request a.platform r.emitted).2.flags =
      Routing.Flags.select a.platform.host.1
        ⟨Start.root out.entry,src.settings a.platform,src.command.action⟩
        (api.inputs a.platform r.emitted)

theorem connected {p : Parts} {binder m api a x r}
    (binds : p.resolve = Inspection.resolve binder)
    (makes : p.translate = compile (attach m))
    (prints : p.assets = assets)
    (sends : p.backend = Routing.Flags.bind api)
    (path : actual (implementation p) a x r) : Connected m api a x r := by
  obtain ⟨load,check,translate,print,send⟩ := path
  change execute (Load.loader p.driver) a x = .done r.selected at load
  change execute p.resolve a r.selected = .done r.checked at check
  change execute p.translate a r.checked = .done r.translated at translate
  change execute (emitter p.assets) a r.translated = .done r.emitted at print
  change execute (sender p.backend) a r.emitted = .done r.delivered at send
  rw [binds] at check
  rw [makes] at translate
  rw [prints] at print
  rw [sends] at send
  have loaded := Load.collected load
  obtain ⟨_,_,_,⟨session,_⟩,_⟩ := loaded.1
  obtain ⟨src,prepared,_⟩ := Load.sameEntry session
  have start := Origins.prepared prepared
  have input := (congrArg Snapshot.flags (Inspection.packets check).snapshot).trans loaded.2.2.1
  obtain ⟨d,_,_,_,planned,_,_,_,lowered,_,_,printed⟩ := delivered translate print
  obtain ⟨out,opts,made,used,rfl⟩ := bindOutput planned
  rw [input,selected prepared] at used
  cases Option.some.inj used
  have envelope : r.emitted.flags = out.entry.prefix ++ (src.settings a.platform).encode := by
    rw [printed,lowered]; rfl
  obtain ⟨i,hit,ran,flags⟩ := Routing.Flags.request send
  rw [envelope,Routing.recover out.entry _ src.command.action rfl] at hit
  cases hit
  have same := Routing.fromBundle (api := Routing.Flags.adapter api) send
  obtain ⟨_,_,_,_,kept,_⟩ := same
  exact ⟨src,out,prepared,start.1,start.2.1,input,made,envelope,kept,ran,flags⟩

-- This is the actual command obligation of Scaffold.Links. It need
-- not be supplied by the author of the remaining semantic proofs.
theorem command {p : Parts} {binder m api}
    (binds : p.resolve = Inspection.resolve binder)
    (makes : p.translate = compile (attach m))
    (prints : p.assets = assets)
    (sends : p.backend = Routing.Flags.bind api) :
    OnRoute p fun a x r =>
      (p.backend.request a.platform r.emitted).1.action = .transpile ↔ generation x := by
  intro a x r _ _ path
  obtain ⟨src,out,_,parsed,_,_,_,envelope,_⟩ := connected binds makes prints sends path
  have sent : execute (sender p.backend) a r.emitted = .done r.delivered := path.2.2.2.2
  rw [sends] at sent
  obtain ⟨i,found,_,req,_⟩ :=
    Routing.fromBundle (api := Routing.Flags.adapter api) sent
  rw [envelope,Routing.recover out.entry _ src.command.action rfl] at found
  cases found
  rw [sends,Routing.Flags.bind,req,generation,Argv.action parsed]
  change src.command.action = .transpile ↔ some (ThorShipPlan.name src.command.action) = some "transpile"
  cases src.command.action <;> decide +kernel

end Production.Publication.Mirror.Envelope
