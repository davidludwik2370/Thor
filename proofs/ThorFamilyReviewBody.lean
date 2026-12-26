import ThorFamilyReviewChain
import ThorFamilySelection
import ThorSemanticProgram

/- The same arithmetic reader used for emission licenses the storage-free
   effect of this body. It must recover the entire chain and last read.
   The result type and purity check are still made on the actual packet. -/
namespace ThorFamilyReviewBody
open ThorFamilyRegistry (wire o input)
open ThorFamilyReader (file)
open ThorFamilyRead (kindEq)
open ThorFamilySelection (expected selected keyword)
open ThorFrontResolve (edge links)
open ThorSemanticSites (kind site)
open ThorSemanticEffects (project sliceType bodyCode paths context decidePaths)
open ThorPermitFlow (Path Legal Closed)
open ThorScalar (admissible)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def exitAt (lib f) := site (file lib f) (expected lib f).last
def result (lib f) := Path.leave (exitAt lib f) ⟨false,[],[]⟩

theorem accounted {lib f} (ok : admissible lib f) :
    let u := file lib f
    let p := expected lib f
    ThorSemanticSites.children u p.body =
      p.rows.map ThorSemanticArithmetic.Line.decl ++ [p.last] ∧
    kind u p.last = "Return" ∧ ∀ r ∈ p.rows, ThorFamilyReviewChain.plain u r :=
  (ThorFamilyReviewChain.coverage (selected ok)).2

theorem immutable {lib f} (ok : admissible lib f) (r)
    (member : r ∈ (expected lib f).rows) :
    ThorSemanticSites.locked (file lib f) r.decl = true :=
  ((accounted ok).2.2 r member).2.1

theorem code {lib f} (ok : admissible lib f) :
    bodyCode (file lib f) (o lib) false = some (.result (exitAt lib f) none none) := by
  simp only [bodyCode,Bool.not_false,ite_true,selected ok]
  rfl

theorem projected {lib f} (ok : admissible lib f) :
    project (file lib f) (o lib) = some (context false,[result lib f]) := by
  let i := o lib
  have s := ThorFamilySignature.segment lib f
  have h := s.get 0 rfl
  simp only [Nat.add_zero] at h
  have proc : kind (file lib f) i = "Procedure" := by rw [kindEq,ThorFrontFrames.tag,h]; rfl
  have name : kind (file lib f) (i+8) = "Ident" := by rw [kindEq,ThorFrontFrames.tag,s.get 8 rfl]; rfl
  have scalar : sliceType (file lib f) (i+8) = false := by
    rw [sliceType,name]
    rfl
  have ⟨p,t,_,r⟩ := ThorFamilySignature.roleLinks ok
  have l : (file lib f).l = links (input lib f) := rfl
  have sig : edge (file lib f).l i "type" = some (i+1) := by rw [edge,l,p]; rfl
  have res : edge (file lib f).l (i+1) "results" = some (i+6) := by rw [edge,l,t]; rfl
  have out : edge (file lib f).l (i+7) "type" = some (i+8) := by rw [edge,l,r]; rfl
  have child := (ThorFamilyChildren.allSites lib f).2.2.2.1
  have intTy := (ThorFamilyUnique.intTypes ok).2
  subst i
  simp only [project,proc,keyword,beq_self_eq_true,Bool.and_self,guard,ite_true,Option.pure_def,
    Option.bind_eq_bind,Option.bind_some,sig,res,child,out,scalar,intTy,Bool.false_or,code ok]
  rfl

theorem clean (lib f) : decidePaths (context false) [result lib f] = none := by
  rfl

theorem legal (lib f) : Legal (context false) (result lib f) :=
  (ThorSemanticEffects.legal ..).mp (clean lib f) _ (.head _)

theorem closed {lib f} (ok : admissible lib f) :
    ∃ g, ThorPermitFlow.run {} (ThorPermitFlow.schedule (result lib f) []) = some g ∧
      ThorPermitOwners.Good g.stock ∧ Closed (context false) g ⟨false,[],[]⟩ := by
  obtain ⟨g,done,good,exit⟩ :=
    (ThorSemanticEffects.allExits (projected ok) (clean lib f)).2 _ (.head _)
  exact ⟨g,done,good,exit (exitAt lib f) _ rfl⟩

theorem accepted {lib f} (ok : admissible lib f) :
    ThorSemanticProgram.selected (file lib f) (.pureBody (o lib)) = some (.ok ()) := by
  simp only [ThorSemanticProgram.selected,projected ok,Option.bind_eq_bind,Option.bind_some,clean]
  rfl

end ThorFamilyReviewBody
