import P3HostBridge

/- The source evaluator can request an unbounded import graph. Rebuild
   the graph in the operational reader from actual filesystem requests.
   The parsed files give a structural bound on the number of requests,
   including duplicate imports. They cannot supply the bytes or edges of
   the rebuilt graph. A missing file reply differs from an absent answer. -/
namespace Production.Standard.Flow.Realize
open PartC Physical
open ThorShipReads (World run)
set_option autoImplicit false

def volume (pages : List ThorFrontDiscovery.Entry) (edges : Physical.Imports) :=
  1 + (pages.flatMap (fun e => (edges e).getD [])).length

def walk (edges : Physical.Imports) : Nat → Walk → ThorShipReads.Task Walk
  | 0,q => if q.pending.isEmpty then .done q else .fail
  | n+1,q =>
    if q.pending.isEmpty then .done q
    else ThorShipReads.bind (Search.recover (advance edges q)) fun
      | none => .done q
      | some next => walk edges n next

def graph (pages : List ThorFrontDiscovery.Entry) (root : Request) (edges : Physical.Imports) :=
  walk edges (volume pages edges) (Physical.initial root)

variable {α : Type} {w : World} {edges : Physical.Imports} {root : Request}

theorem recovered {query : ThorShipReads.Task α} {r}
    (ok : run w (Search.recover query) = some r) : run w query = r := by
  induction query with
  | done | fail => exact Option.some.inj ok
  | ask q k ih =>
    simp only [Search.recover,run,Option.bind_eq_some_iff] at ok
    obtain ⟨v,hit,yes⟩ := ok
    simp [run,hit,ih v yes]

theorem discovered {n q final} (soFar : Walked w edges root q)
    (reached : run w (walk edges n q) = some final) :
    Discovery.discover w edges root = some final := by
  apply Discovery.reached.mpr
  induction n generalizing q with
  | zero =>
    rw [walk] at reached
    split at reached
    · rename_i done
      cases reached
      exact ⟨soFar,.inl (List.isEmpty_iff.mp done)⟩
    · contradiction
  | succ n ih =>
    rw [walk] at reached
    split at reached
    · rename_i done
      cases reached
      exact ⟨soFar,.inl (List.isEmpty_iff.mp done)⟩
    · rename_i more
      rw [ThorShipReads.chain] at reached
      obtain ⟨answer,got,next⟩ := Option.bind_eq_some_iff.mp reached
      cases answer with
      | none =>
        cases next
        exact ⟨soFar,.inr (recovered got)⟩
      | some q' =>
        exact ih (.more soFar (by simpa using more) (recovered got)) next

theorem faithful {pages final} (ran : run w (graph pages root edges) = some final) :
    Discovery.discover w edges root = some final :=
  discovered (n := volume pages edges) .start ran

def awaitWalk (k : Walk → Host.Plan) : ThorShipReads.Task Walk → Host.Plan
  | .done q => k q
  | .fail => .unsupported
  | .ask q rest => .ask q fun v => awaitWalk k (rest v)

theorem waited {task : ThorShipReads.Task Walk} {q} (got : run w task = some q)
    (k : Walk → Host.Plan) (es) :
    run w (Host.schedule es (awaitWalk k task)) = run w (Host.schedule es (k q)) := by
  induction task with
  | done => cases got; rfl
  | fail => contradiction
  | ask a f ih =>
    obtain ⟨v,replied,next⟩ := Option.bind_eq_some_iff.mp got
    simp only [awaitWalk,Host.schedule,run,replied,Option.bind_some]
    exact ih v next

end Production.Standard.Flow.Realize
