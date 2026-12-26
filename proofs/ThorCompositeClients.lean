import ThorCompositeBehavior
import ThorRegionLocal

/- Bind a source declaration against the actual call engine. The target
   initializer and the target continuation both use the emitted image.
   They do not consult a source ABI oracle. -/
namespace ThorCompositeClients
open ThorCompositionPilot (World)
open ThorCompositeAssembly (Config)
open ThorCompositeMachine (engines allLevels)
open ThorInvokeLink (client linkedClient Directory)
open ThorLocalSource (Declaration)
open ThorFrontGrammar (Stop)
open ThorLocalAccess (Admitted)
open ThorLocalTyping (parts)
open ThorLocalNative (markers)
open ThorLocalEmission (Preservation)
open ThorExpressions (Value domain ready)
open ThorExpressionLocal (check extra accepted)
open ThorComposition (mode build Composed availableFlows)
open ThorRegionExit (Env signal drain Run)
open ThorRegionLocal (Bindings after before)
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
variable {n : Nat} {A : Type}

abbrev Unit := ThorCompositeAssembly.Unit
def context (c : Config) (u : Unit n) (l d cfg api input ds) :=
  client cfg api input c.engine.math signal ((engines c.engine n).read l d) u.graph l d ds

def operands (c : Config) (u : Unit n) (l d cfg api input ds raw scope) :=
  let front := context c u l d cfg api input ds
  let back := linkedClient cfg api input c.engine.math ((engines c.engine n).step l d)
    (ThorCompositeAssembly.lower c u).code l d ds
  ThorExpressions.family (ThorExpressionLink.front front) back
    (ThorExpressionLink.translate (ThorTyped.lower cfg)) signal (ThorExpressionLocal.read front raw scope)

def source (c : Config) (u : Unit n) (l d cfg) :=
  let a := (engines c.engine n).read l d
  ThorExpressions.evaluate (ThorInvokeProgram.src a
    (ThorInvokeProgram.source a c.engine.math u.graph l d) cfg) signal

def target (c : Config) (u : Unit n) (l d cfg) :=
  let b := (engines c.engine n).step l d
  ThorExpressions.execute (ThorInvokeProgram.dst b
    (ThorInvokeProgram.target b c.engine.math (ThorCompositeAssembly.lower c u).code l d) cfg) signal

def compileBody (c : Config) (n : Nat) (cfg) :=
  ThorRegionCode.lower (ThorExpressions.lower (ThorInvokeProgram.translate (engines c.engine n).emit cfg))

-- Prove the initializer permissions and expression links, then compose
-- the new bindings with an arbitrary region and outer unwind stack.
variable {i : ThorLocalHistory.Inputs}
theorem declaration (c : Config) (u : Unit n) (l d : Nat) (env : Env)
    (api input ds) {child w k start pre ts tok tail it sep o batch}
    (inputAt : child w k = i) (on : ThorLocalHistory.enabled w i = true)
    (atDecl : k.skip = pre.length)
    (src : ThorLocalSource.Source w.source start (pre ++ (ts ++ tok::tail)))
    (dec : Declaration {} ts it sep) (stop : Stop tok)
    (ad : Admitted i.ops i.accepts i.layout i.scope i.store i.other (parts it.tree)
      (ThorLocalAccess.frozen it) o batch) (past : ThorLocalHistory.History)
    (ops : i.ops = extra w.source)
    (all : ∀ e ∈ (parts it.tree).initializers,
      check (context c u l d env.cfg api input ds) w.source i.scope (mode it o) e = true)
    (s : ThorRegionCode.Stmt (ThorExpressions.Source (ThorInvokeProgram.Op (ThorCompositeMachine.Inputs n))))
    (rt : Bindings A) (fs : List Run) (zero ambient capture world) :
    let family := operands c u l d env.cfg api input ds w.source i.scope
    let cleanup := (markers ts).map Prod.fst
    let part := parts it.tree
    let word := env.cfg.word
    let values := fun b => ThorExpressionSlots.runtime (A := A) b word zero ambient capture
    ∃ p dst cs, ThorLocalHistory.after child past w k = .active (some p) ∧
      p.item = it ∧ p.obs = o ∧ p.batch = batch ∧
      build family (ThorLocalHistory.after child past w k) = some ⟨p.output,o,batch,cs⟩ ∧
      Preservation w.source ts it p.output dst cleanup i.ops i.accepts i.scope o ∧
      Admitted i.ops i.accepts i.layout i.scope i.store i.other (parts dst.tree)
        (ThorLocalAccess.frozen it) o batch ∧
      let srcCheck := ThorExpressionSlots.prepare false word part.initializers.isEmpty o.slots
        (ThorLocalEmission.evaluate family.source part.initializers world)
      let dstCheck := ThorExpressionSlots.prepare true word cs.isEmpty o.slots
        (ThorComposition.stack family cs world [])
      let lhs := ThorLocalEmission.sourceRun (values false) part o.slots cleanup family.source world []
      let rhs := ThorComposition.run (values true) p.output o family cs world []
      dstCheck = srcCheck ∧
      (dstCheck >>= fun _ => rhs.map (after env (target c u l d env.cfg) l (compileBody c n env.cfg s) rt fs)) =
      (srcCheck >>= fun _ => lhs.map (fun e => drain fs (before env (source c u l d env.cfg) l s rt e))) := by
  have support := (allLevels c.engine n).1 l d
  have link := ThorInvokeLink.clientLink support (ThorTyped.Contexts.canonical env.cfg)
    api input c.engine.math signal u.graph l d ds
  have each : ∀ e ∈ (parts it.tree).initializers, ThorComposition.Ready (domain World) i (mode it o)
      (operands c u l d env.cfg api input ds w.source i.scope) e := by
    intro e mem
    obtain ⟨_,access⟩ := availableFlows ad mem
    exact ready link signal (accepted ops (all e mem)) access
  obtain ⟨p,dst,cs,got,item,obs,store,pr,stat,ok⟩ :=
    ThorComposition.history inputAt on atDecl src dec stop ad past each
  exact ⟨p,dst,cs,got,item,obs,store,ThorComposition.delivered got item obs store ok,pr,stat,
    ThorRegionLocal.declaration ok (ThorInvokeLink.region support c.engine.math u.graph l d env.cfg)
      env l s rt fs zero ambient capture world⟩

end ThorCompositeClients
