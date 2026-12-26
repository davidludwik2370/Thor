import ThorPrintExecution
import ThorPrintSplice
import ThorPrintNames

namespace ThorPrintBoundary
open ThorPrintOrigins (Fragment Image rows text marks locate)
open ThorPrintNames (View Symbol observe linkedNames)
open ThorPrintExecution (parse recover intended)
open ThorPrintSyntax (tree declaration)
open ThorFrontFiles (Flags)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem installed : (include_str "../rust/src/print_plan.rs") = ThorPrintPlan.rust := by
  decide +kernel

-- Construct the target image from the very rows used for byte lookups.
-- The template contributes configuration only, never alternate file bytes.
abbrev Output := String × String × Fragment
def project (cfg : ThorFrontDiscovery.Image) (img : Image) (fs : List Output) :=
  { cfg with overlay := [], disk := fs.map fun (dir,name,x) =>
      {dir,name,raw := (rows img x).flatMap Prod.fst} }

def accept (cfg img fs root flags fuel limit depth user generated) (wanted : View) :=
  observe (project cfg img fs) root flags fuel limit depth == some wanted &&
    linkedNames user generated wanted

theorem file {cfg img fs dir name x} (inFiles : (dir,name,x) ∈ fs) :
    (⟨dir,name,text img x⟩ : ThorFrontDiscovery.Entry) ∈
      ThorFrontDiscovery.files (project cfg img fs) := by
  simp [ThorFrontDiscovery.files,project,ThorPrintOrigins.unchanged]
  exact ⟨dir,name,x,inFiles,rfl,rfl,rfl⟩

theorem projectRead {cfg img fs root flags n m d user generated v}
    (ok : accept cfg img fs root flags n m d user generated v = true) :
    ∃ w ns loaded, ThorSemanticBoundary.derive true (project cfg img fs) root flags n m d =
        some (w,ns,loaded,v.results) ∧
      (∀ k, k ∈ v.results.map Prod.fst ↔ ThorFrontBodies.Reached w k) ∧
      (∀ loc ans, (loc,ans) ∈ v.links →
        ThorFrontProject.resolve w.catalog (ThorSemanticScope.project loaded) loc = ans) ∧
      (∀ sym ∈ generated, sym ∈ v.names ∧ sym.2.1.isSome = true ∧
        ∀ priv ∈ user, ThorPrintNames.overlaps sym priv = false) ∧
      ∀ sym ∈ user, sym ∈ v.names := by
  simp only [accept,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨w,ns,loaded,h,_,answers,all⟩ := ThorPrintNames.linked ok.1
  exact ⟨w,ns,loaded,h,all,answers,fun _ mem => ThorPrintNames.privateFile ok.2 mem,
    ThorPrintNames.reflected ok.2⟩

theorem unique {cfg img fs root flags n m d user generated v v'}
    (a : accept cfg img fs root flags n m d user generated v = true)
    (b : accept cfg img fs root flags n m d user generated v' = true) : v = v' := by
  simp only [accept,Bool.and_eq_true,beq_iff_eq] at a b
  exact Option.some.inj (a.1.symm.trans b.1)

-- Token comparisons are insufficient for retained text, including blank
-- lines, escaped strings and comments. Compare actual bytes and origins.
def matchesRows (img : Image) (x : Fragment) (out : ThorInput.Bytes) (segments : List ThorPrintOrigins.Segment) (annotations : List ThorPrintOrigins.Mark) :=
  (out == segments.flatMap Prod.fst && ThorPrintOrigins.equivalent segments (rows img x)) &&
    annotations == marks img 0 x

theorem retained {img x out ss ms} (ok : matchesRows img x out ss ms = true) :
    out = text img x ∧
    (∀ i, (locate i ss).map Prod.fst = out[i]?) ∧
    (∀ i u f a b, locate i ss = some (u,f,a,b,true) → (img f)[a]? = some u ∧ b = a+1) ∧
    (∀ a b k o, (a,b,k,o) ∈ ms → ∃ pre inner post, out = pre ++ inner ++ post ∧
      a = pre.length ∧ b = a + inner.length) := by
  simp only [matchesRows,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨rfl,packed⟩,rfl⟩ := ok
  obtain ⟨eq,every⟩ := ThorPrintOrigins.packed packed
  refine ⟨eq.trans (ThorPrintOrigins.unchanged _ _),fun i => ThorPrintOrigins.partition i _,
    fun i _ _ _ _ h => (ThorPrintOrigins.origin ((every i).symm.trans h)).2,?_⟩
  intro a b k o mem
  rw [eq,ThorPrintOrigins.unchanged]
  simpa using ThorPrintOrigins.annotated mem

def extract (out : ThorInput.Bytes) (a b : Nat) := (out.drop a).take (b-a)

theorem extracted {img x out ss ms a b k o}
    (ok : matchesRows img x out ss ms = true) (mem : (a,b,k,o) ∈ ms) :
    ∃ pre post, out = pre ++ extract out a b ++ post ∧ a = pre.length ∧ b ≤ out.length := by
  obtain ⟨pre,mid,post,rfl,rfl,rfl⟩ := (retained ok).2.2.2 a b k o mem
  refine ⟨pre,post,?_,rfl,?_⟩
  · simp [extract]
  · simp

-- A changed type annotation, identifier, or parsed initializer is independently
-- observable even if the initializer computes the same scalar at run time.
theorem typed {raw id ty x id' ty' y}
    (ok : declaration raw = some (id,ty,x))
    (mutated : id ≠ id' ∨ ty ≠ ty' ∨ x ≠ y) :
    declaration raw ≠ some (id',ty',y) := by
  rw [ok]
  simp only [ne_eq,Option.some.injEq,Prod.mk.injEq]
  rintro ⟨rfl,rfl,rfl⟩
  simp at mutated

theorem execution {img x out ss ms a b k o order f}
    (ok : matchesRows img x out ss ms = true) (mem : (a,b,k,o) ∈ ms)
    (read : parse (extract out a b) = some (order,tree f)) (atom op skip release rt) :
    let raw := extract out a b
    (∃ pre post, out = pre ++ raw ++ post ∧ a = pre.length ∧ b ≤ out.length) ∧
    (recover atom op skip release raw).map (ThorRenderExecution.execute rt) =
      some (ThorRenderExecution.evaluate rt (.scope (order.map release) (intended atom op skip f))) :=
  ⟨extracted ok mem, ThorPrintExecution.execution read atom op skip release rt⟩

-- Rewriting elsewhere in the same file does not invalidate the decoded
-- instructions. In particular both endpoint insertions stay outside them.
theorem edited {out : ThorInput.Bytes} {edits : List (ThorPrintSplice.Patch Nat)} {p q order f}
    (sorted : ThorPrintCuts.sorted 0 out.length (ThorPrintSplice.plan edits))
    (width : p < q) (valid : q ≤ out.length)
    (apart : ∀ e ∈ edits, e.2.1 ≤ p ∨ q ≤ e.1)
    (read : parse (extract out p q) = some (order,tree f)) (atom op skip release rt) :
    let bounds := ThorPrintCuts.interval (ThorPrintSplice.plan edits) p q
    let final := ThorPrintSplice.applyEdits out 0 edits
    let raw := extract final bounds.1 bounds.2
    bounds.2 ≤ final.length ∧ raw = extract out p q ∧
    (recover atom op skip release raw).map (ThorRenderExecution.execute rt) =
      some (ThorRenderExecution.evaluate rt (.scope (order.map release) (intended atom op skip f))) := by
  obtain ⟨size,same⟩ := ThorPrintSplice.retain sorted (Nat.zero_le p) width valid apart
  have bound := (ThorPrintCuts.bounds sorted (Nat.le_of_lt width) valid).2
  rw [← ThorPrintSplice.count sorted] at bound
  refine ⟨bound,?_⟩
  have sep := Bool.eq_false_iff.mpr (show ¬ (p == q) = true by simp; omega)
  simp only [extract,ThorPrintCuts.interval,sep,size,Nat.add_sub_cancel_left,same]
  exact ⟨trivial,ThorPrintExecution.execution read atom op skip release rt⟩

end ThorPrintBoundary
