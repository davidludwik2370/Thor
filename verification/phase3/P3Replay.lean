import P3Journal

namespace Production.Journal
open PartC
open ThorShipStore (Key Program)
open ThorShipReads (World run)
set_option autoImplicit false

-- The current invocation contributes its own writes as well. All reads
-- in one run see the previous read's edits. The read continuation can
-- change both the next set of writes and the lookup key.
inductive Script (α : Type) where
  | endRun (result : Answer Target)
  | demand (writes : List Edit) (slot : String) (key : Key) (world : World)
      (after : Option α → Script α)

variable {α : Type}
def choose (p : Program α) (dec : Decode α) (d : Disk) (slot : String) (k : Key) (w : World) :=
  match read dec d slot k w with
  | some x => some x
  | none => run w (p k)

theorem chooseEq (p : Program α) (dec : Decode α) (d : Disk) (s k w)
    (h : sound p dec d) : choose p dec d s k w = run w (p k) := by
  unfold choose
  cases r : read dec d s k w with
  | none => rfl
  | some => exact (equivalent h r).symm

def physical (p : Program α) (dec : Decode α) (a : Attempt) (n : Nat) (d : Disk) :
    Script α → Answer Target
  | .endRun r => r
  | .demand writes s k w rest =>
    let next := (a.concurrent n ++ writes).foldl change d
    physical p dec a (n+1) next (rest (choose p dec next s k w))

-- At each actual read, require only provenance for the writes on this
-- prefix. Do not assume that every conceivable continuation is reachable.
def originTrace (p : Program α) (dec : Decode α) (a : Attempt) (n : Nat) (d : Disk) :
    Script α → Prop
  | .endRun _ => True
  | .demand writes s k w rest =>
    let edits := a.concurrent n ++ writes
    let next := edits.foldl change d
    admissibleWrites p dec d edits ∧
      originTrace p dec a (n+1) next (rest (choose p dec next s k w))

-- The projection records a miss (eviction) or the actual dependency
-- witness for the decoded hit. The origin world is never used to supply
-- a new source answer. The request still uses its own current world.
noncomputable def events (p : Program α) (dec : Decode α) (d : Disk) (s : String) :
    List ThorShipStore.Event := by
  classical
  exact match (d.published s).bind dec with
  | none => [.evict 0]
  | some packet =>
    if origin : ThorShipStore.Origin p packet then
      [.write 0 packet.1 (Classical.choose origin) true]
    else [.evict 0]

noncomputable def project (p : Program α) (dec : Decode α) (a : Attempt) (n : Nat)
    (d : Disk) : Script α → Reads α
  | .endRun r => .finish r
  | .demand writes s k w rest =>
    let next := (a.concurrent n ++ writes).foldl change d
    .use (events p dec next s) (0,k,w)
      (fun answer => project p dec a (n+1) next (rest answer))

theorem agreement (p : Program α) (dec : Decode α) (a : Attempt) (n : Nat)
    (d : Disk) (r : Script α) (inv : sound p dec d) (ok : originTrace p dec a n d r) :
    physical p dec a n d r = replayReads p (project p dec a n d r) := by
  rw [adaptiveReplay]
  induction r generalizing n d with
  | endRun => rfl
  | demand writes s k w rest ih =>
    have next := history inv ok.1
    have more := ih _ (n+1) _ next ok.2
    rw [chooseEq _ _ _ _ _ _ next] at more
    simp only [physical,project,coldReads,chooseEq _ _ _ _ _ _ next]
    exact more

structure Service where
  Item : Type
  program : Program Item
  decoder : Decode Item
  requests : Attempt → Input → Script Item

def Service.run (b : Service) (a : Attempt) (x : Input) :=
  physical b.program b.decoder a 0 (a.past.foldl change empty) (b.requests a x)

noncomputable def Service.plan (b : Service) : CachePlan where
  alpha := b.Item
  program := b.program
  reads a x := project b.program b.decoder a 0 (a.past.foldl change empty) (b.requests a x)
  freshAttempt := isolated

def Service.provenance (b : Service) (a : Attempt) (x : Input) :=
  admissibleWrites b.program b.decoder empty a.past ∧
  originTrace b.program b.decoder a 0 (a.past.foldl change empty) (b.requests a x)

theorem replay (c : Compiler) (b : Service)
    (realized : ∀ a x, demanded c.allowed c.source a x →
      c.ordinary a x = b.run a x ∧ b.provenance a x) : Replayed c b.plan := by
  intro a x req
  obtain ⟨same,h,p⟩ := realized a x req
  rw [same]
  exact agreement _ _ _ _ _ _ (history (by simp [sound,empty]) h) p

end Production.Journal
