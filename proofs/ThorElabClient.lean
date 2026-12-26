import ThorElabProgram

/- Type checking remains bidirectional across the earlier clients. A
   successful target inspection of lowered code implies the corresponding
   source judgment, including nested recovery and both short-circuit arms. -/
namespace ThorElabClient
open ThorExpressions
open ThorLocalTyping (boolean Scope Fact Observation Parts Operators Accepts)
open ThorElabTypes (children forest)
open ThorCompositionPilot (World)
open ThorInvokeProgram (inside recursion src dst source target compile translate Program)
open ThorInvokeLink (scalar scalarSupport)
open ThorExpressionOps (Op)
variable {W I J : Type}
set_option maxHeartbeats 2600000
set_option maxRecDepth 14000

def declaration (ops : Operators) (a : Accepts) (s : Scope) (p : Parts) :
    Option Observation := do
  let ts ← children ops s p.annotation
  let hint ← ThorLocalTyping.hintOf (ts.map Fact.meaning)
  let vs ← children ops s p.initializers
  let slots ← ThorLocalTyping.assign a p.ids hint (vs.map Fact.meaning)
  let after ← ThorLocalTyping.install s slots
  return ⟨ts,vs,hint,slots,after⟩

theorem localTypes {ops a s p o} :
    declaration ops a s p = some o ↔ ThorLocalTyping.Checks ops a s p o := by
  rw [← ThorLocalTyping.exactCheck]
  simp only [declaration,forest,ThorLocalTyping.check]

theorem inversion {a : Engine W I} {b : Engine W J} {f} (link : Link a b f)
    {e ts} (ok : inspect b.signatureOf (lower f e) = some ts) :
    Well a.signatureOf e ts := by
  induction e generalizing ts with
  | values xs =>
    simp [lower,inspect] at ok
    subst ts; exact .values _
  | pair x y ix iy =>
    simp [lower,inspect,Option.bind_eq_some_iff] at ok
    obtain ⟨_,hx,_,hy,rfl⟩ := ok
    exact .pair (ix hx) (iy hy)
  | apply i e ih =>
    simp [lower,inspect,link.shape,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨_,h,rfl,rfl⟩ := ok
    exact .apply _ (ih h)
  | choose g x y ig ix iy =>
    simp [lower,inspect,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨_,hg,rfl,_,hx,_,hy,rfl,rfl⟩ := ok
    exact .choose (ig hg) (ix hx) (iy hy)
  | short k g y ig iy =>
    cases k <;> simp [lower,inspect,bit,guard,Option.bind_eq_some_iff] at ok
    · obtain ⟨_,hg,rfl,hy,rfl⟩ := ok
      exact .short _ (ig hg) (iy hy)
    · obtain ⟨_,hg,rfl,_,hy,rfl,rfl⟩ := ok
      exact .short _ (ig hg) (iy hy)
  | recover p x y ix iy =>
    simp [lower,inspect,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨_,hy,_,hx,rfl,rfl⟩ := ok
    exact .recover _ (ix hx) (iy hy)

theorem exactTypes {a : Engine W I} {b : Engine W J} {f} (link : Link a b f) (e ts) :
    inspect b.signatureOf (lower f e) = some ts ↔ Well a.signatureOf e ts :=
  ⟨inversion link,inspected link⟩

-- No assumed typing oracle for procedure applications. Inspect the image
-- through the signatures determined by the linked recursive call engine.
theorem allOperations (lib) (ds : Program Op) (loops depth cfg e ts) :
    let a := src (scalar false lib) (source (scalar false lib) lib ds loops depth) cfg
    let b := dst (scalar true lib)
      (target (scalar true lib) lib (compile (fun _ => id) ds) loops depth) cfg
    inspect b.signatureOf (lower (translate (fun _ => id) cfg) e) = some ts ↔
      Well a.signatureOf e ts :=
  exactTypes (inside (scalarSupport lib) (recursion (scalarSupport lib) lib ds loops depth) cfg) e ts

end ThorElabClient
