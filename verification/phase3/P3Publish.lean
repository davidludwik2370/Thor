import P3Send
import P3Chain

namespace Production.Publication
open PartC Delivery
set_option autoImplicit false

-- Adjacent assets come from a plan of actual reads of the resource
-- world. They are not read out of the previously delivered target.
abbrev Assets := Lowered → ThorShipReads.Task Tree

inductive Work where
  | print (l : Lowered)
  | helper (l : Lowered) (printed : Tree) (origin : List (Site × Site))
  | request (l : Lowered) (files : Tree) (origin : List (Site × Site))
  | finish (l : Lowered) (b : Bundle)

def finish (b : Bundle) : Answer Bundle :=
  if ((b.files ++ b.resources).map Prod.fst).Nodup then .done b
  else .failed "multiple producers for one output"

def emitter (assets : Assets) : Machine Lowered Bundle Emit where
  State := Work
  enter _ := .print
  kind
    | .print _ => .print
    | .helper .. => .helper
    | .request .. => .library
    | .finish .. => .finish
  step a
    | .print l => .next (.helper l (sources l.pieces) (maps l.pieces))
    | .helper l text origin => .next (.request l (text ++ l.helpers) origin)
    | .request l files origin =>
      match ThorShipReads.run a.platform.resources (assets l) with
      | none => .halt (.failed "missing resource")
      | some rs => .next (.finish l ⟨files,l.arguments,rs,origin,l.hostTrace⟩)
    | .finish _ b => .halt (finish b)

def assembled (l : Lowered) (rs : Tree) : Bundle :=
  ⟨sources l.pieces ++ l.helpers,l.arguments,rs,maps l.pieces,l.hostTrace⟩

theorem evaluates (assets a l) :
    execute (emitter assets) a l =
      match ThorShipReads.run a.platform.resources (assets l) with
      | none => .failed "missing resource"
      | some rs => finish (assembled l rs) := by
  apply reached
  refine .next rfl (.next rfl ?_)
  generalize eq : ThorShipReads.run a.platform.resources (assets l) = out
  cases out with
  | none =>
    apply Runs.halt
    simp [emitter,eq]
  | some rs =>
    refine Runs.next (t := Work.finish l (assembled l rs)) ?_ (.halt rfl)
    simp [emitter,eq,assembled]

theorem emitted {assets a l b} (ok : execute (emitter assets) a l = .done b) :
    assemble l b.resources = some b ∧
    (∃ trace, ThorShipReads.capture a.platform.resources (assets l) = some (b.resources,trace) ∧
      ThorShipReads.valid a.platform.resources trace = true) := by
  rw [evaluates] at ok
  cases h : ThorShipReads.run a.platform.resources (assets l) with
  | none => rw [h] at ok; contradiction
  | some rs =>
    rw [h] at ok
    change finish (assembled l rs) = .done b at ok
    unfold finish at ok
    split at ok
    · rename_i unique
      cases ok
      have captured := ThorShipReads.agreement a.platform.resources (assets l)
      rw [h,Option.map_eq_some_iff] at captured
      obtain ⟨⟨got,trace⟩,read,equal⟩ := captured
      change got = rs at equal
      subst got
      exact ⟨by simp only [assemble]; split; rfl; exact absurd unique (by assumption),
        trace,read,ThorShipReads.exactReads read⟩
    · contradiction

theorem revisionNames {j : Delivery.Job} {ds b t} (retry :
    react j ds (.edits b) = .next (.command t)) :
    b.files.map Prod.fst = j.bundle.files.map Prod.fst ∧
    b.resources = j.bundle.resources ∧ t.index = j.index + 1 := by
  simp only [react] at retry
  split at retry
  · split at retry
    · rename_i ok
      cases retry; exact ⟨ok.2.2.2,ok.2.2.1,rfl⟩
    · contradiction
  · contradiction

-- In particular the first command already sees the emitted files.
-- A later command can differ in the text after a diagnostic rewrite.
theorem initialRevision {native raw n c b past t}
    (ok : Successful native raw n c b past t) :
    ∃ more, t.launches = past ++ [(c,b.files ++ b.resources)] ++ more := by
  cases ok with
  | accepted => exact ⟨[],by simp [Delivery.finish]⟩
  | modules _ _ _ rest | serial _ _ _ rest | rewrite _ _ _ rest =>
    obtain ⟨_,_,_,h,_⟩ := launchLog rest
    exact ⟨_, by rw [h,List.append_assoc (past ++ _)]⟩

end Production.Publication
