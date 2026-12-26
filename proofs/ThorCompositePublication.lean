import ThorCompositeEvidence

/- Substitute physically present Odin fragments anywhere in a composite
   image. A missing replacement leaves the existing instruction in place.
   A supplied replacement must parse with the same cleanup order and
   expression tree. It cannot be silently skipped on a mismatch. -/
namespace ThorCompositePublication
open ThorInput (Bytes)
open ThorCompositePrint (Context printed original engine)
open ThorPrintExecution (parse recover)
open ThorPrintSyntax (Tok Form read tree)
open ThorPrintBoundary (accept matchesRows extract project)
open ThorPrintOrigins (locate)
open ThorCompositeMachine (Engines Outputs engines enter imported write)
open ThorCompositeAssembly (Config Source Object emit)
open ThorCompositeBehavior (valid left right Args)
open ThorHelperCode (Runtime)
open ThorRenderExecution (Register execute)
open ThorCompositionPilot (World)
open ThorHelperEffects (Act)
open ThorExpressions (extend)
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
variable {n : Nat}

abbrev Replacement := List String → List Tok → Option Bytes

def agrees (table : Replacement) : Prop :=
  ∀ order ts raw, table order ts = some raw →
    ∃ x, read [] none [] ts = some x ∧ parse raw = some (order,x)

def physical (table : Replacement) (rt : Runtime) (c : Context) (order : List String)
    (ts : List Tok) : Act World Register :=
  match table order ts with
  | none => printed rt c order ts
  | some raw =>
    match recover c.atom c.op c.skip c.release raw with
    | none => fun w => .leave 1 w
    | some code => execute rt code

theorem action {table} (ok : agrees table) (rt) : physical table rt = printed rt := by
  funext c order ts
  unfold physical
  split
  · rfl
  · rename_i raw hit
    obtain ⟨x,a,b⟩ := ok order ts raw hit
    cases h : ThorPrintExecution.lower c.atom c.op c.skip x <;> simp [printed,ThorCompositePrint.decoded,recover,a,b,h]

-- Build the table from actual marked bytes. Check all proposed rows up
-- front, including duplicates and those in unexecuted conditional arms.
abbrev Entry := List String × ThorPrintSyntax.Expr × Bytes

def lookup : List Entry → Replacement
  | [],_,_ => none
  | (o,x,b)::xs,order,ts =>
    if o == order && read [] none [] ts == some x then some b else lookup xs order ts

def check (xs : List Entry) := xs.all fun (o,x,b) => parse b == some (o,x)

theorem checked {xs} (ok : check xs) : agrees (lookup xs) := by
  intro order ts raw
  induction xs with
  | nil => intro h; contradiction
  | cons e xs ih =>
    rcases e with ⟨o,x,b⟩
    simp only [check,List.all_cons,Bool.and_eq_true,beq_iff_eq] at ok
    simp only [lookup]
    split
    · rename_i yes
      simp only [Bool.and_eq_true,beq_iff_eq] at yes
      intro eq
      cases eq
      exact ⟨_,yes.2,yes.1 ▸ ok.1⟩
    · exact ih ok.2

theorem used {xs order x b} (m : (order,x,b) ∈ xs) {ts}
    (same : read [] none [] ts = some x) : (lookup xs order ts).isSome := by
  induction xs with
  | nil => contradiction
  | cons e xs ih =>
    rcases e with ⟨o,y,bs⟩
    rcases List.mem_cons.mp m with eq | more
    · cases eq; simp [lookup,same]
    · rw [lookup]; split
      · rfl
      · exact ih more

-- Lift a replacement through all the intermediate dispatchers. In
-- particular an inner program in an operand cannot keep a
-- different dispatcher from its statically enclosing program.
def steps (ctx : ThorCompositeMachine.Context) (table : Replacement) :
    (n : Nat) → Engines (Outputs n)
  | 0 => fun l d c => extend (ThorHelperProgram.target ctx.runtime ctx.math c)
      (extend (write true) (extend (imported true ctx.workspace l d)
        (engine (physical table ctx.runtime))))
  | k+1 => fun l d c => extend (steps ctx table k l d c) (enter (steps ctx table k) ctx.math l d)

theorem replace {table} (ok : agrees table) (ctx n) : steps ctx table n = (engines ctx n).step := by
  induction n with
  | zero => rw [steps,action ok]; rfl
  | succ k ih => rw [steps,ih]; rfl

def observe (table : Replacement) (c : Config) (o : Object n) (a : Args) :=
  ThorCompositeMachine.machine (steps c.engine table n) c.engine.math o.code o.entry a.1 a.2

theorem delivered (c) (s : Source n) (ok : valid c s) :
    ∃ u obj, ThorCompositeAssembly.read c s = some u ∧
      (∀ h pool, emit {c with history := h,pool := pool} s = some obj) ∧
      ∀ xs, check xs → (∀ p x b, (p,x,b) ∈ xs → ∀ ts, read [] none [] ts = some x →
        (lookup xs p ts).isSome) ∧
      ∀ a, observe (lookup xs) c obj a = left c u a ∧
        (ThorInvokeHistory.Diverges (observe (lookup xs) c obj a) ↔
          ¬∃ r, ThorInvokeHistory.Completes (left c u a) r) := by
  obtain ⟨_,_,u,o,_,_,_,got,_,_,same,images⟩ := ThorCompositeEvidence.whole c s ok
  refine ⟨u,o,got,fun h pool => (images h pool).1,fun xs yes =>
    ⟨fun _ _ _ m _ t => used m t,fun a => ?_⟩⟩
  rw [observe,replace (checked yes)]
  exact same a

-- Tie a candidate to the actual file in the project, its selected
-- interval, the checked symbol view and the original source map.
theorem located {cfg img files root flags fuel limit depth user generated view}
    (names : accept cfg img files root flags fuel limit depth user generated view)
    {dir file part out ss ms a b label origin order x}
    (fileIn : (dir,file,part) ∈ files) (rows : matchesRows img part out ss ms)
    (mark : (a,b,label,origin) ∈ ms) (ok : check [(order,x,extract out a b)]) :
    (⟨dir,file,out⟩ : ThorFrontDiscovery.Entry) ∈
        ThorFrontDiscovery.files (project cfg img files) ∧
    (∃ pre post, out = pre ++ extract out a b ++ post ∧ a = pre.length ∧ b ≤ out.length) ∧
    (∀ i u f lo hi, locate i ss = some (u,f,lo,hi,true) → (img f)[lo]? = some u ∧ hi = lo+1) ∧
    (∀ sym ∈ generated, sym ∈ view.names ∧ sym.2.1.isSome = true ∧
      ∀ priv ∈ user, ThorPrintNames.overlaps sym priv = false) ∧
    (∀ sym ∈ user, sym ∈ view.names) ∧ parse (extract out a b) = some (order,x) := by
  obtain ⟨_,_,_,_,_,_,privateNames,kept⟩ := ThorPrintBoundary.projectRead names
  obtain ⟨eq,_,orig,_⟩ := ThorPrintBoundary.retained rows
  exact ⟨eq.symm ▸ ThorPrintBoundary.file fileIn,ThorPrintBoundary.extracted rows mark,
    orig,privateNames,kept,by simpa [check] using ok⟩

end ThorCompositePublication
