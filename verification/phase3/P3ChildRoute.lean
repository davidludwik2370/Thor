import P3ChildAccount

/- The verified command chain supplies the cwd and executable, even
   after a source rewrite or both kinds of native retry. This consequence
   concerns the isolated model. Warm/native correspondence still needs
   the separate cache and delivery obligations. -/
namespace Production.Delivery.Child
open PartC Routing Publication Publication.Mirror Publication.Mirror.Envelope Scaffold
open Production.Standard.Provision (binary)
open ThorShipCall (Call)
set_option autoImplicit false

variable {s : Services} {a : Attempt} {n : Nat} {c : Call} {b : Bundle} {t : Target}

theorem lastReceipt {past} (steps : Ledger s a n c b past t) (count : n = past.length) :
    ∃ prior last fileSet,
      t.command = some last ∧ t.launches = prior ++ [(last,t.files)] ∧
      fileSet.flags = b.flags ∧ fileSet.files ++ fileSet.resources = t.files ∧
      Explained s a prior.length last fileSet .accepted := by
  induction steps with
  | accepted got =>
    rw [count] at got
    exact ⟨_,_,_,rfl,rfl,rfl,rfl,got⟩
  | modules _ _ ih | serial _ _ ih => exact ih (by simp [count])
  | rewrite item _ ih =>
    obtain ⟨_,_,why⟩ := item
    obtain ⟨_,_,_,_,fixup⟩ := why
    obtain ⟨pre,last,bundle,cmd,log,flags,files,accepted⟩ := ih (by simp [count])
    exact ⟨pre,last,bundle,cmd,log,flags.trans (stable fixup).1.1,files,accepted⟩

def Ended (s : Services) (a : Attempt) (x : Input) (cmd : Argv.Command) (t : Target) :=
  ∃ prior last bytes result,
    t.command = some last ∧ t.launches = prior ++ [(last,t.files)] ∧
    last.1 = Origins.tool a.platform cmd ∧
    binary a.platform last.1 = some bytes ∧ Scope.bytes bytes ∧ bytes ≠ [] ∧
    s.launch bytes a.platform prior.length x.cwd last t.files = some result ∧
    result.status = .exit 0 ∧ result.timedOut = false ∧ result.oversized = false

theorem route {p : Parts} {binder m x r cmd}
    (binds : p.resolve = Inspection.resolve binder)
    (makes : p.translate = compile (attach m))
    (prints : p.assets = Resources.assets)
    (sends : p.backend = Flags.bind (integration s))
    (path : actual (implementation p) a x r)
    (parsed : Argv.parse x.argv = some cmd)
    (plain : cmd.action ∈ [ThorShipPlan.Action.build,.run,.vet]) :
    Ended s a x cmd r.delivered := by
  obtain ⟨src,out,_,original,cwd,_,_,flags,_,sent,_⟩ :=
    connected binds makes prints sends path
  cases Option.some.inj (parsed.symm.trans original)
  have regular : src.command.action ≠ .transpile := by
    intro eq
    simp [eq] at plain
  have done : execute (sender p.backend) a r.emitted = .done r.delivered := path.2.2.2.2
  rw [sends] at done
  simp only [Sent,regular,ite_false] at sent
  obtain ⟨final,_,chosen,_,matchesImage⟩ := sent
  rcases checked done with gen | ⟨first,steps⟩
  · rw [gen.1] at chosen
    contradiction
  obtain ⟨pre,last,files,lastCall,log,aligned,unchanged,cap,
    ⟨image,bytes,decoded,resolved,nonempty,good,called⟩,result⟩ := lastReceipt steps rfl
  cases Option.some.inj (chosen.symm.trans lastCall)
  rw [aligned,flags,recover out.entry (src.settings a.platform) src.command.action rfl] at decoded
  cases decoded
  refine ⟨pre,final,bytes,cap,chosen,log,matchesImage.1,resolved,good,nonempty,?_,
    result.1,result.2.1,result.2.2.1⟩
  rw [cwd,← unchanged]
  exact called

end Production.Delivery.Child
