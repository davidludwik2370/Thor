import ThorParsedExits

/- A concrete approval is required at every active row. Failed or
   unsupported body construction cannot be converted to an empty set
   of exits. Distinguish definite rejection from unavailable evidence. -/
namespace ThorParsedMandatory
open ThorParsedReview
open ThorParsedPermission (Decision)
open ThorParsedChecks (view sheet)
open ThorSemanticProgram (marked implementation selected controlling)
open ThorFrontProject (resolve)
open ThorSemanticEffects (bodyCode context project)
open ThorParsedExits (Expand)
open ThorParsedGraph (Entry)
open ThorFrontFlow (summary fetch Store Origin)
set_option maxRecDepth 10000
set_option maxHeartbeats 2300000

theorem allRows {c p f src a n}
    (yes : decideAll (checks c p) = .allow)
    (pos : (f,src,.parsed a) ∈ ThorOccurrenceProject.project c)
    (mem : n ∈ a.nodes) (on : n.state = .enabled) :
    ∀ x ∈ row c p f (view c p f a) n.site.2, x = .allow :=
  fun _ m => (complete _).mp yes _ (every pos mem on m)

theorem allExits {c p f src a n}
    (yes : decideAll (checks c p) = .allow)
    (pos : (f,src,.parsed a) ∈ ThorOccurrenceProject.project c)
    (mem : n ∈ a.nodes) (on : n.state = .enabled)
    (pureBody : fnAt (view c p f a) n.site.2) :
    let u := view c p f a
    ∃ owned code ps, project u n.site.2 = some (context owned,ps) ∧
      bodyCode u n.site.2 owned = some code ∧ ps ≠ [] ∧
      (∀ out, Expand [code] [] [] [none] out ↔ out = ps.map some) ∧
      ∀ path ∈ ps, ThorPermitFlow.Legal (context owned) path := by
  have good := allRows yes pos mem on (lift f (selected (view c p f a) (.pureBody n.site.2)))
    (by simp [row,pureBody])
  cases q : project (view c p f a) n.site.2 with
  | none => simp [lift,selected,q] at good
  | some z =>
    obtain ⟨ctx,ps⟩ := z
    obtain ⟨owned,code,rfl,got,nonempty,all⟩ := ThorParsedExits.body q
    cases r : ThorSemanticEffects.decidePaths (context owned) ps with
    | some e => simp [lift,selected,q,r] at good
    | none => exact ⟨owned,code,ps,q,got,nonempty,all,(ThorSemanticEffects.legal ..).mp r⟩

theorem contracts {c p f src a n}
    (yes : decideAll (checks c p) = .allow)
    (pos : (f,src,.parsed a) ∈ ThorOccurrenceProject.project c)
    (mem : n ∈ a.nodes) (on : n.state = .enabled)
    (mark : marked (view c p f a) n.site.2) :
    let u := view c p f a
    ∃ s ps, ThorSemanticContract.read u n.site.2 = some s ∧ ThorSemanticContract.exits u s = some ps ∧
      ∀ path ∈ ps, ∀ x ∈ s.claims, ∃ b, ThorSemanticContract.status path = some b ∧
        ThorPermitFlow.projection x.slot ((ThorPermitFlow.order path).map ThorPermitFlow.emit
          |>.filterMap ThorPermitFlow.effect) = if ThorContracts.active x.on b then [.release] else [] := by
  have good := allRows yes pos mem on (lift f (implementation (view c p f a) n.site.2))
    (by simp [row,mark])
  have done : implementation (view c p f a) n.site.2 = some (.ok ()) := by
    unfold lift at good
    split at good <;> simp_all
  obtain ⟨s,ps,h,k,acts⟩ := ThorSemanticProgram.implemented done
  exact ⟨s,ps,h,k,fun path m => ThorSemanticContract.precise (acts path m)⟩

theorem references {c p f src a n j d x v}
    (yes : decideAll (checks c p) = .allow)
    (pos : (f,src,.parsed a) ∈ ThorOccurrenceProject.project c)
    (mem : n ∈ a.nodes) (on : n.state = .enabled)
    (kind : ["Ident","Selector"].contains (ThorSemanticSites.kind (view c p f a) n.site.2))
    (useSite : (j,x) ≠ (f,n.site.2))
    (dest : resolve c p (f,n.site.2) = some (j,d,x))
    (fromFile : sheet c p j = some v) (contract : marked v d) :
    let u := view c p f a
    ∃ stmt, controlling u n.site.2 = some stmt ∧
      ThorParsedTransfer.transfer c p f u stmt = some .allow := by
  have good : ∀ x ∈ reference c p f (view c p f a) n.site.2, x = .allow :=
    fun x h => allRows yes pos mem on x (List.mem_append_right _ h)
  simp only [reference,kind,Bool.not_true,Bool.false_eq_true,↓reduceIte] at good
  cases b : controlling (view c p f a) n.site.2 with
  | none => simp [useSite,dest,fromFile,contract,b] at good
  | some stmt =>
    refine ⟨stmt,b,?_⟩
    cases t : ThorParsedTransfer.transfer c p f (view c p f a) stmt <;>
      simp [useSite,dest,fromFile,contract,b,t] at good ⊢
    exact good

-- A call through a formal is not a proven nil call. At an open entry
-- point it still needs an actual origin from its calling context.
def fixed (es : List Entry) (pureFn : Bool) : Origin → Bool
  | .formal _ => false
  | .fixed loc => es.any fun e =>
    e.1.proc == loc && e.1.env.isEmpty && (!pureFn || e.2.2.origin.overlays.contains (.syntaxForm .overlay "PureFunction"))

def covers (es : List Entry) (s : Store) (v : ThorFrontExpr.Indirect) :=
  let os := fetch s (.call v.observed.callSite)
  !os.isEmpty && os.all (fixed es v.handler.pureFn)

def handlers (limit : Nat) (es : List Entry) (e : Entry) :=
  (summary limit e.2.1.flow).any fun s => e.2.1.via.all (covers es s)

theorem reachable {limit es e v exit xs o} (ok : handlers limit es e)
    (useSite : v ∈ e.2.1.via) (run : ThorFrontFlow.Runs e.2.1.flow [] exit xs)
    (normal : exit = .normal ∨ exit = .done)
    (reaches : (.call v.observed.callSite,o) ∈ xs) :
    ∃ child ∈ es, o = .fixed child.1.proc ∧ child.1.env = [] := by
  simp only [handlers,Option.any_eq_true] at ok
  obtain ⟨s,h,r⟩ := ok
  have all := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp r v useSite)
  have one := List.all_eq_true.mp all.2 o
    (ThorFrontFlow.member.mpr (ThorFrontFlow.covered h run normal reaches))
  cases o with
  | formal _ => contradiction
  | fixed k =>
    simp only [fixed,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff] at one
    obtain ⟨a,b,⟨c,d⟩,_⟩ := one
    exact ⟨a,b,by rw [c],d⟩

def verdict (img root flags fuel limit) :=
  match report img root flags with
  | some (.reject d) => Decision.reject d
  | some .allow =>
    if (ThorParsedTargets.derive img root flags fuel limit).any (fun (triple : ThorFrontCatalog.World × ThorSemanticScope.Files × List Entry) =>
      triple.2.2.all (handlers limit triple.2.2)) then .allow else .unknown
  | _ => .unknown

theorem admitted {img root flags fuel limit} :
    verdict img root flags fuel limit = .allow ↔
    ∃ w fs es, ThorParsedTargets.derive img root flags fuel limit = some (w,fs,es) ∧
      (∀ x ∈ checks w.catalog (ThorSemanticScope.project fs), x = .allow) ∧
      ∀ e ∈ es, handlers limit es e := by
  cases found : ThorParsedTargets.derive img root flags fuel limit with
  | none =>
    cases read : report img root flags with
    | none => simp [verdict,read]
    | some x => cases x <;> simp [verdict,found,read]
  | some triple =>
    obtain ⟨w,fs,es⟩ := triple
    rw [verdict,agreement found,found]
    cases q : decideAll (checks w.catalog (ThorSemanticScope.project fs)) <;>
      simp [← complete,and_assoc,q]
end ThorParsedMandatory
