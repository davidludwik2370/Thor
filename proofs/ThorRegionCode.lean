import ThorRegionLoops

/- Region syntax is resolved before this pass. Labels and return slots
   are identities, not spellings. A defer binds the remaining suffix of
   its own scope. Its deferred statement is itself a region. -/
namespace ThorRegionCode
open ThorCompositionPilot (World)
open ThorTyped (Site)
open ThorRegionExit
open ThorRegionSwitch (Eval Rows Choice Branches Table)
open ThorRegionLoops (Loop)
open ThorAssignments (Assignment Destination mapDest)
variable {E F : Type}
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

inductive Atom (E : Type) where
  | effect (x : E)
  | assign (a : Assignment E)
  | update (op : ThorExpressionOps.Op) (dst : Destination E) (rhs : E)
  | choice (p : Site) (ds : List (Destination E)) (arms : Choice E)
  | give (p : Site) (x : E)
  | bare (p : Site)
  | branch (k : Jump) (label : Nat) (p : Site)

inductive Instruction (F : Type) where
  | discard (x : F)
  | commit (a : Assignment F)
  | modify (op : ThorExpressionOps.Op) (dst : Destination F) (rhs : F)
  | dispatch (p : Site) (ds : List (Destination F)) (arms : Branches F)
  | publish (p : Site) (x : F)
  | deliver (p : Site)
  | transfer (k : Jump) (label : Nat) (p : Site)

def atom (env : Env) (ev : Eval E) : Atom E → Run
  | .effect e => fun w => bindOut false env (ev e w) (fun _ => pass)
  | .assign a => fun w =>
    bindOut false env (ThorAssignments.source ev env.cfg.word a w) (fun _ => pass)
  | .update op d x => fun w => bindOut false env
      (ThorPlaceComposition.compound ev env.cfg.word env.lib op d x w) (fun _ => pass)
  | .choice p ds x => ThorRegionSwitch.assign env ev p ds x
  | .give p e => fun w => bindOut false env (ev e w) (returned false env.cfg env.results p)
  | .bare p => capture env.results p
  | .branch k n p => jump k n p

def instruction (env : Env) (run : Eval F) : Instruction F → Run
  | .discard e => fun w => bindOut true env (run e w) (fun _ => pass)
  | .commit a => fun w =>
    bindOut true env (ThorAssignments.target run env.cfg.word a w) (fun _ => pass)
  | .modify op d x => fun w => bindOut true env
      (ThorPlaceComposition.modify run env.cfg.word env.lib op d x w) (fun _ => pass)
  | .dispatch p ds t => ThorRegionSwitch.saveAssign env run p ds t
  | .publish p e => fun w => bindOut true env (run e w) (returned true env.cfg env.results p)
  | .deliver p => capture env.results p
  | .transfer k n p => jump k n p

def emit (g : E → F) : Atom E → Instruction F
  | .effect e => .discard (g e)
  | .assign a => .commit (ThorAssignments.emit g a)
  | .update op d x => .modify op (mapDest g d) (g x)
  | .choice p ds x => .dispatch p (ds.map (mapDest g)) (ThorRegionSwitch.lower g x)
  | .give p e => .publish p (g e)
  | .bare p => .deliver p
  | .branch k n p => .transfer k n p

structure Linked (ev : Eval E) (run : Eval F) (g : E → F) : Prop where
  agrees : ∀ e, run (g e) = ev e
  compound : ∀ word lib op d rhs w,
    ThorPlaceComposition.modify run word lib op (mapDest g d) (g rhs) w =
      ThorPlaceComposition.compound ev word lib op d rhs w

variable {ev : Eval E} {run : Eval F} {g : E → F}

theorem instructions (h : Linked ev run g) (env x) :
    instruction env run (emit g x) = atom env ev x := by
  have ret (p) : returned true env.cfg env.results p = returned false env.cfg env.results p :=
    funext fun xs => returnsSame ..
  cases x <;> funext w <;>
    simp only [atom,instruction,emit,h.agrees,h.compound,ThorAssignments.assignment h.agrees,
      ThorRegionSwitch.switchWrite h.agrees,ret,bindSame]

-- Statement switches may have an implicit no-op miss. Resolved exhaustive
-- switches trap on a fabricated unmatched value. No fallthrough in a
-- result switch. Its selected arm supplies a result or never completes.
inductive Miss where
  | next | impossible

def missing (p : Site) : Miss → Run
  | .next => pass
  | .impossible => fail p .panic

inductive Stmt (E : Type) where
  | skip
  | exec (a : Atom E)
  | seq (first rest : Stmt E)
  | deferred (cleanup suffix : Stmt E)
  | located (endSite : Site) (cleanup : Site → Stmt E) (suffix : Stmt E)
  | block (id : Nat) (body : Stmt E)
  | branch (p : Site) (guard : E) (yes no : Stmt E)
  | switch (p : Site) (id : Nat) (selector : E) (rows : Rows E) (miss : Miss)
      (arm : Nat → Stmt E)
  | loop (l : Loop) (guard : Nat → E) (body post : Stmt E)

inductive Code (F : Type) where
  | nop
  | action (op : Instruction F)
  | chain (first rest : Code F)
  | push (cleanup suffix : Code F)
  | onExit (endSite : Site) (cleanup : Site → Code F) (suffix : Code F)
  | boundary (id : Nat) (body : Code F)
  | split (p : Site) (guard : F) (yes no : Code F)
  | dispatch (p : Site) (id : Nat) (selector : F) (table : Table F) (miss : Miss)
      (arm : Nat → Code F)
  | cycle (l : Loop) (guard : Nat → F) (body post : Code F)

def lower (g : E → F) : Stmt E → Code F
  | .skip => .nop
  | .exec a => .action (emit g a)
  | .seq a b => .chain (lower g a) (lower g b)
  | .deferred f rest => .push (lower g f) (lower g rest)
  | .located p f rest => .onExit p (fun q => lower g (f q)) (lower g rest)
  | .block id body => .boundary id (lower g body)
  | .branch p x a b => .split p (g x) (lower g a) (lower g b)
  | .switch p id x rows miss arm =>
    .dispatch p id (g x) (ThorRegionSwitch.table g rows) miss (fun i => lower g (arm i))
  | .loop l test body post =>
    .cycle l (fun i => g (test i)) (lower g body) (lower g post)

open ThorRegionLoops (condition casesFrom jumpTable stopped guardAt)

-- The observation index bounds visits in each loop, not program size.
-- Subregions can observe their own loops up to the same depth.
def source (env : Env) (ev : Eval E) (depth : Nat) : Stmt E → Run
  | .skip => pass
  | .exec op => atom env ev op
  | .seq a b => fun w => thenRun (source env ev depth a w) (source env ev depth b)
  | .deferred f rest => fun w =>
    protect (source env ev depth rest w) (source env ev depth f)
  | .located p f rest => fun w =>
    let r := source env ev depth rest w
    protect r (source env ev depth (f (trigger p r.exit)))
  | .block id body => fun w => stopped id (source env ev depth body w)
  | .branch p x a b => fun w =>
    condition false env p (ev x w) (source env ev depth a) (source env ev depth b)
  | .switch p id x rows miss arm =>
    ThorRegionSwitch.choose env ev p x rows
      (fun i => casesFrom p id (fun j => source env ev depth (arm j)) (rows.length-i) i)
      (missing p miss)
  | .loop l test body post =>
    ThorRegionLoops.loop env l (guardAt env l.site ev test)
      (source env ev depth body) (source env ev depth post) depth 0

-- The target keeps pending actions on a stack. A nested region runs with
-- its own stack before the enclosing continuation decides whether to pop.
def execute (env : Env) (run : Eval F) (depth : Nat) : Code F → List Run → Run
  | .nop,fs => fun w => drain fs (pass w)
  | .action op,fs => fun w => drain fs (instruction env run op w)
  | .chain a b,fs => fun w =>
    let r := execute env run depth a [] w
    match r.exit with
    | .normal => execute env run depth b fs r.world
    | _ => drain fs r
  | .push f rest,fs => execute env run depth rest (execute env run depth f []::fs)
  | .onExit p f rest,fs => fun w =>
    invokeAt p (fun q => execute env run depth (f q) []) fs (execute env run depth rest [] w)
  | .boundary id body,fs => fun w => drain fs (stopped id (execute env run depth body [] w))
  | .split p x a b,fs => fun w =>
    drain fs (condition true env p (run x w) (execute env run depth a [])
      (execute env run depth b []))
  | .dispatch p id x t miss arm,fs => fun w =>
    drain fs (ThorRegionSwitch.lookup env run p x t
      (fun i => jumpTable p id (fun j => execute env run depth (arm j) []) (t.count-i) i)
      (missing p miss) w)
  | .cycle l test body post,fs => fun w =>
    drain fs (ThorRegionLoops.cycle env l run test
      (execute env run depth body []) (execute env run depth post []) depth 0 w)

theorem scheduled (h : Linked ev run g) (env n s fs w) :
    execute env run n (lower g s) fs w = drain fs (source env ev n s w) := by
  induction s generalizing fs w with
  | skip => rfl
  | exec => simp only [lower,execute,source,instructions h]
  | seq a b ia ib =>
    simp only [lower,execute,ia,ib,source,drain,thenRun]
    cases (source env ev n a w).exit <;> rfl
  | deferred f rest clean suffix =>
    have eq : execute env run n (lower g f) [] = source env ev n f :=
      funext fun u => clean [] u
    simp only [lower,execute,suffix,eq,unwind,source]
  | located p f rest clean suffix =>
    have eq (q) : execute env run n (lower g (f q)) [] = source env ev n (f q) :=
      funext fun u => clean q [] u
    simp only [lower,execute,suffix,eq,drain,ThorRegionExit.located,source]
  | block id body ih => simp only [lower,execute,source,ih,drain]
  | branch p x a b ia ib =>
    have eq : execute env run n (lower g a) [] = source env ev n a :=
      funext fun u => ia [] u
    have eq' : execute env run n (lower g b) [] = source env ev n b :=
      funext fun u => ib [] u
    simp only [lower,execute,source,eq,eq',h.agrees,ThorRegionLoops.conditionSame]
  | switch p id x rows miss arm ih =>
    have eq (j) : execute env run n (lower g (arm j)) [] = source env ev n (arm j) :=
      funext fun u => ih j [] u
    simp only [lower,execute,source,eq,ThorRegionLoops.fallthrough,
      ThorRegionSwitch.selection h.agrees]
    rfl
  | loop l test body post ib ip =>
    have eq : execute env run n (lower g body) [] = source env ev n body :=
      funext fun u => ib [] u
    have eq' : execute env run n (lower g post) [] = source env ev n post :=
      funext fun u => ip [] u
    simp only [lower,execute,source,eq,eq',ThorRegionLoops.iteration h.agrees]

theorem full (h : Linked ev run g) (env n s w) :
    finish env.results (execute env run n (lower g s) [] w) =
      finish env.results (source env ev n s w) := by
  rw [scheduled h]; rfl

variable {I J : Type} {a : ThorExpressions.Engine World I} {b : ThorExpressions.Engine World J}
    {f : I → J}

theorem expressions (h : ThorExpressions.Link a b f) (sig) :
    Linked (ThorExpressions.evaluate a sig) (ThorExpressions.execute b sig)
      (ThorExpressions.lower f) :=
  ⟨ThorExpressions.preserved h sig,ThorPlaceComposition.compoundOrder h sig⟩

-- This instance includes the 8.3 canonical expression lowering and
-- the 8.4 place extension. No simulation assumption on the region.
open ThorExpressionLink (Context front back translate Inputs)
theorem canonical (c : Context) (rs handler n)
    (s : Stmt (ThorPlaceOps.Term Inputs)) (w : World) :
    let env : Env := ⟨c.cfg,rs,handler,c.lib⟩
    let g := ThorExpressions.lower (Sum.map (translate (ThorTyped.lower c.cfg)) id)
    let dst := ThorExpressions.execute (ThorExpressions.extend (back c)
      (ThorPlaceOps.engine true c.cfg)) signal
    let src := ThorExpressions.evaluate (ThorExpressions.extend (front c)
      (ThorPlaceOps.engine false c.cfg)) signal
    finish rs (execute env dst n (lower g s) [] w) = finish rs (source env src n s w) :=
  full (expressions (ThorPlaceOps.addPlaces
    (ThorExpressionLink.link c (ThorTyped.Contexts.canonical c.cfg)) c.cfg) signal) _ _ _ _

end ThorRegionCode
