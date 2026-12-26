import ThorFamilyReach
import ThorFamilySchedule

/- Remove the graph, signature table and empty callback summaries from
   the general frontend obligations. Keep the coherence and review guards
   exactly as implemented, including their failure behavior. -/
namespace ThorFamilyGraph
open ThorFamilyWorld (world)
open ThorFamilyCatalog (image)
open ThorFamilyReach (key entry nodes)
open ThorFamilyFrontend (graph inferred project typed checked)
open ThorFrontCanonical (coherent)
open ThorSemanticBoundary (details Signatures)
open ThorScalar (File admissible)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem constructed {lib f} (ok : admissible lib f) :
    graph lib f = some (world lib f,nodes lib f) := by
  have small : (nodes lib f).length < 80 := by cases lib <;> simp [nodes]
  simp only [graph,ThorFamilyWorld.built ok,Option.bind_eq_bind,Option.bind_some,
    ThorFamilyReach.budget ok,small,ite_true]
  rfl

theorem discovered {lib f} (ok : admissible lib f) :
    ThorFrontClosure.compute (image lib f) "input" [] 80 =
      some (world lib f,nodes lib f) :=
  (ThorFamilyFrontend.compute ok).trans (constructed ok)

theorem accepted {lib f report w ns} (ok : admissible lib f)
    (pass : ThorFrontCompose.check (image lib f) "input" [] report = some (w,ns)) :
    w = world lib f ∧ ns = nodes lib f := by
  let n := report.rows.length+1
  have x := ThorFrontClosure.stable (ThorFrontClosure.fromReport pass) (max n 80)
    (Nat.le_max_left n 80)
  have y := ThorFrontClosure.stable (discovered ok) (max n 80) (Nat.le_max_right n 80)
  exact Prod.mk.inj (Option.some.inj (x.symm.trans y))

theorem summaries (lib f limit) :
    (nodes lib f).all (fun node => (ThorFrontFlow.summary limit node.2.flow).isSome) = true := by
  apply List.all_eq_true.mpr
  rintro ⟨k,t⟩ seen
  have skip := (ThorFamilyReach.noCalls seen).2.2.1
  simp only [skip]
  rfl

def consistent (lib f) :=
  coherent (world lib f) (nodes lib f) (ThorSemanticScope.project (project lib f))

theorem infer {lib f} (ok : admissible lib f) :
    inferred lib f =
      if consistent lib f then some (world lib f,nodes lib f,project lib f) else none := by
  simp only [inferred,constructed ok,Option.bind_eq_bind,Option.bind_some,summaries,guard,
    consistent]
  split <;> rename_i h <;> simp only [h] <;> rfl

def signatures (lib : Bool) (f : File) : Signatures :=
  (key lib f,[(⟨none,.atom "int" false⟩,⟨8,8,1⟩)]) ::
    if lib then [] else [(entry f,[])]

theorem integer (w : ThorFrontCatalog.World) (depth : Nat) :
    ThorSemanticLayout.layout true ⟨{word := .w64},16⟩ w (depth+1) (.atom "int" false) =
      some (⟨8,8,1⟩,[]) := by
  have primitive : ThorSemanticLayout.leaf ⟨{word := .w64},16⟩ (.atom "int" false) =
      some ⟨8,8,1⟩ := by decide +kernel
  rw [ThorSemanticLayout.layout,primitive] <;> try (intros; contradiction)
  rfl

theorem table (lib f) :
    ((nodes lib f).map Prod.fst).mapM (details true ⟨{word := .w64},16⟩ (world lib f) 12) =
      some (signatures lib f) := by
  have single : ThorSemanticLayout.outputs true ⟨{word := .w64},16⟩ (world lib f) 12
      (key lib f) (ThorFamilyWorld.body lib f) =
      some [(⟨none,.atom "int" false⟩,⟨8,8,1⟩)] := by
    have inst : ThorFrontResults.instantiate (key lib f).env (ThorFamilyWorld.body lib f).results =
        some [⟨none,.atom "int" false⟩] := rfl
    simp only [ThorSemanticLayout.outputs,inst,Option.bind_eq_bind,Option.bind_some,
      List.mapM_cons,integer _ 11]
    rfl
  cases lib <;>
    simp only [nodes,Bool.false_eq_true,ite_false,ite_true,List.map_cons,List.map_nil,
      List.mapM_cons,List.mapM_nil,details,ThorFamilyReach.findBody,ThorFamilyReach.findEntry,single,
      Option.bind_eq_bind,Option.bind_some] <;> rfl

theorem layout (lib f) :
    ThorFamilyResolution.layout lib f (signatures lib f) = true := by
  have eq : ThorFrontApply.Key.mk (0,(ThorFamilyPlan.derived lib f).start) [] = key lib f := rfl
  simp only [ThorFamilyResolution.layout,signatures,eq,List.lookup_cons,beq_self_eq_true]
  rfl

theorem types {lib f} (ok : admissible lib f) :
    typed lib f =
      if consistent lib f then some (world lib f,nodes lib f,project lib f,signatures lib f)
      else none := by
  rw [typed,infer ok]
  split
  · simp only [Option.bind_eq_bind,Option.bind_some,table]; rfl
  · rfl

theorem derive {lib f} (ok : admissible lib f) :
    ThorSemanticBoundary.derive true (image lib f) "input" [] 80 32 12 =
      if consistent lib f then some (world lib f,nodes lib f,project lib f,signatures lib f)
      else none :=
  (ThorFamilyFrontend.derived ok).trans (types ok)

def obligations (lib : Bool) (f : File) :=
  consistent lib f && match checked lib f with
    | some (.ok _) => true
    | _ => false

theorem equivalent {lib f} (ok : admissible lib f) :
    ThorFamilyPacket.tree lib f = obligations lib f := by
  rw [ThorFamilyResolution.equivalent ok,ThorFamilyResolution.obligations,types ok,obligations]
  cases consistent lib f with
  | false => rfl
  | true =>
    cases checked lib f with
    | none => rfl
    | some verdict =>
      cases verdict
      · rfl
      · exact layout lib f

theorem correct {d salt} (managed : ThorIndexPublish.Tracked ThorSharedRoute.scope d)
    (freshName : ThorSharedOutput.validSalt salt)
    (semantics : ∀ lib f, admissible lib f = true →
      (ThorScalar.text .thor lib f).length ≤ 65536 → obligations lib f = true)
    (W : Type) (w es slot) :
    ThorBoundary.Correct (ThorFamily.programs W) (ThorFamily.outputModel W salt)
      (ThorSharedPilot.translate w d salt es slot) :=
  ThorFamilyPacket.correct managed freshName
    (fun lib f ok len => (equivalent ok).trans (semantics lib f ok len)) W w es slot

end ThorFamilyGraph
