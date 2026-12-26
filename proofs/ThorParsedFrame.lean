import ThorParsedMaterial
import ThorSemanticLayout

/- The argument/local space contains parameters and named results in
   declaration order. The return packet also retains unnamed output slots.
   Layout is a function of the selected specialization and target, never a
   supplied table. Inline record expansion stops at a descriptor. -/
namespace ThorParsedFrame
open ThorSemanticLayout (layout target Answer place outputs)
open ThorElabLayout (Field Size ABI Position)
open ThorParsedGraph (Entry)
open ThorFrontCatalog (World)
open ThorFrontInfer (Ty)
open ThorFrontBodies (initial)
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

abbrev Pack := List (String × Ty)
abbrev Frame := ThorTyped.Key × List (String × Nat) × Answer × Answer

def pack (native : Bool) (abi : ABI) (w : World) (depth : Nat) (slots : Pack) :
    Option Answer := do
  let fields ← slots.mapM fun (name,t) => do
    let (size,_) ← layout native abi w depth (ThorFrontExpr.localType t)
    return (⟨name,t,size⟩ : Field)
  return place native fields

theorem placed (abi w depth slots) :
    pack true abi w depth slots = pack false abi w depth slots := by
  simp only [pack,ThorSemanticLayout.same,ThorSemanticLayout.placement]

theorem field {abi w depth slots answer} (ok : pack true abi w depth slots = some answer) :
    answer.2.map (fun p => (p.field.name,p.field.ty)) = slots ∧
    ∀ p ∈ answer.2, p.byte + p.field.size.bytes ≤ answer.1.bytes ∧
      p.cell + p.field.size.cells ≤ answer.1.cells ∧
      ∃ ps, layout false abi w depth (ThorFrontExpr.localType p.field.ty) = some (p.field.size,ps) := by
  unfold pack at ok
  obtain ⟨fields,all,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  have spec : (place true fields).2.map Position.field = fields := by
    rw [ThorSemanticLayout.placement]
    exact ThorElabLayout.declared {} {} fields
  have sub : fields.map (fun p => (p.name,p.ty)) = slots ∧
      ∀ p ∈ fields, ∃ ps, layout false abi w depth (ThorFrontExpr.localType p.ty) = some (p.size,ps) := by
    clear spec ok
    induction slots generalizing fields with
    | nil => simp at all; subst fields; simp
    | cons x xs ih =>
      rcases x with ⟨name,t⟩
      simp only [List.mapM_cons,bind,Option.bind_eq_some_iff,ThorSemanticLayout.same] at all
      obtain ⟨_,⟨⟨sz,ps⟩,hit,a⟩,_,rest,b⟩ := all
      cases a
      cases b
      simp only [ThorSemanticLayout.same] at ih
      obtain ⟨names,ys⟩ := ih _ rest
      exact ⟨by simp [names],fun p m => by
        rcases List.mem_cons.mp m with rfl|later
        · exact ⟨ps,hit⟩
        · exact ys p later⟩
  constructor
  · simpa [List.map_map,Function.comp_def] using
      (congrArg (List.map fun x => (x.name,x.ty)) spec).trans sub.1
  · intro p m
    have bounds := ThorSemanticLayout.offsets m
    exact ⟨bounds.1,bounds.2,sub.2 _ (spec ▸ List.mem_map_of_mem (f := Position.field) m)⟩

-- Arrays, nominal wrappers and embedded records all consume layout
-- constructors. Counting record declarations alone drops even [2]int
-- in a file without records. Use the finite source size as a conservative
-- expansion allowance. Exhaustion is still an unsupported projection.
def depthOf (w : World) := w.catalog.hs.foldl (fun n h => n+h.source.raw.length) 1

def frame (native : Bool) (abi : ABI) (w : World) (es : List Entry) (e : Entry) :
    Option Frame := do
  let b ← w.bodies.find? (·.start == e.1.proc)
  let env ← initial ⟨w,b,e.1⟩
  guard (env.scope.localNames.map Prod.fst == env.sites.map Prod.fst)
  let args ← pack native abi w (depthOf w) env.scope.localNames
  let os ← ThorFrontResults.instantiate e.1.env b.results
  let returns ← pack native abi w (depthOf w) (os.map fun o =>
    ((o.label.map ThorFrontRead.str).getD "_",o.ty))
  return (ThorParsedTypes.key es e.1,env.sites,args,returns)

theorem stable (abi w es e) : frame true abi w es e = frame false abi w es e := by
  simp only [frame,placed]

def frames (native : Bool) (img : ThorFrontDiscovery.Image) (root : String) (flags : ThorFrontFiles.Flags) (fuel limit : Nat) : Option (List Frame) := do
  let abi ← target img
  let (w,_,es) ← ThorParsedTargets.derive img root flags fuel limit
  guard (ThorParsedMandatory.verdict img root flags fuel limit == .allow)
  es.mapM (frame native abi w es)

theorem project (img root flags fuel limit) :
    frames true img root flags fuel limit = frames false img root flags fuel limit := by
  have H : frame true = frame false := by funext a b c d; exact stable ..
  simp only [frames,H]

theorem input {img root flags fuel limit w fs es e abi k ids slots r}
    (derived : ThorParsedTargets.derive img root flags fuel limit = some (w,fs,es))
    (mem : e ∈ es) (done : frame true abi w es e = some (k,ids,slots,r)) :
    k = ThorParsedTypes.key es e.1 ∧
    ∃ b ∈ w.bodies, b.start = e.1.proc ∧
      ∃ env, initial ⟨w,b,e.1⟩ = some env ∧ env.sites = ids ∧
        slots.2.map (fun p => (p.field.name,p.field.ty)) = env.scope.localNames ∧
        ThorFrontBodies.readBody ⟨w,b,e.1⟩ env = some (e.2.1,[]) := by
  have base := (ThorParsedTrace.trace (ThorParsedTargets.derived.mp derived).1 mem).2
  unfold ThorFrontBodies.analyze at base
  obtain ⟨b,found,_,_,env,init,more⟩ := by
    simp only [bind,Option.bind_eq_some_iff] at base
    exact base
  unfold frame at done
  rw [found] at done
  simp only [bind,Option.bind_some,init,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at done
  obtain ⟨_,_,_,placedSlots,_,_,_,_,eq⟩ := done
  cases eq
  refine ⟨rfl,b,List.mem_of_find?_eq_some found,by simpa using List.find?_some found,
    env,init,rfl,(field placedSlots).1,?_⟩
  obtain ⟨⟨t,ts⟩,read,h⟩ := more
  cases ts with
  | cons => contradiction
  | nil =>
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    exact read
end ThorParsedFrame
