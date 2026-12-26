import ThorInput

/- A computation chooses the next read *after* seeing the previous reply.
   A dependency is the answer, including absence, and not just the path.
   Errors are separate from successful negative observations. -/
namespace ThorShipReads
open ThorInput (Bytes)

inductive Query where
  | binding (path : String)
  | listing (dir : String)
  | file (dir name : String)
  | tool (path : String)
  | environment (name : String)
  deriving DecidableEq, Repr

inductive Value where
  | missing
  | resolved (path : String)
  | members (names : List String)
  | data (raw : Bytes)
  deriving DecidableEq, Repr

abbrev World := Query → Option Value
abbrev Trace := List (Query × Value)

inductive Task (α : Type) where
  | done (value : α)
  | fail
  | ask (query : Query) (next : Value → Task α)

def bind (t : Task α) (f : α → Task β) : Task β :=
  match t with
  | .done a => f a
  | .fail => .fail
  | .ask q k => .ask q (fun v => bind (k v) f)

def run (w : World) : Task α → Option α
  | .done a => some a
  | .fail => none
  | .ask q k => (w q).bind fun v => run w (k v)

theorem chain (w) (t : Task α) (f : α → Task β) :
    run w (bind t f) = (run w t).bind (fun a => run w (f a)) := by
  induction t with
  | fail | done => rfl
  | ask q k ih => cases h : w q <;> simp [bind,run,h,ih]

def capture (w : World) : Task α → Option (α × Trace)
  | .done a => some (a,[])
  | .fail => none
  | .ask q k => (w q).bind fun v =>
    (capture w (k v)).map fun (x,rs) => (x,(q,v)::rs)

def valid (w : World) (rs : Trace) := rs.all fun (q,v) => w q == some v

theorem observed {w rs} : valid w rs = true ↔ ∀ q v, (q,v) ∈ rs → w q = some v := by
  simp [valid,List.all_eq_true]

theorem invalid {w rs q v} (h : (q,v) ∈ rs) (changed : w q ≠ some v) : valid w rs = false :=
  Bool.eq_false_iff.mpr (fun yes => changed (observed.mp yes q v h))

theorem agreement (w) (t : Task α) :
    (capture w t).map Prod.fst = run w t := by
  induction t with
  | fail | done => rfl
  | ask q k ih =>
    cases h : w q with
    | none => simp [capture,run,h]
    | some v =>
      simp only [capture,run,h,Option.bind_some,← ih v]
      cases capture w (k v) <;> rfl

theorem exactReads {w t x rs} (h : capture w (t : Task α) = some (x,rs)) :
    valid w rs = true := by
  induction t generalizing rs with
  | fail => contradiction
  | done => cases h; rfl
  | ask q k ih =>
    simp [capture,Option.bind_eq_some_iff,Option.map_eq_some_iff] at h
    obtain ⟨v,hv,_,rest,hk,rfl,rfl⟩ := h
    simp [valid,hv] at *
    exact ih _ hk

theorem replay {w w' t x rs} (h : capture w (t : Task α) = some (x,rs))
    (hit : valid w' rs = true) : capture w' t = some (x,rs) := by
  induction t generalizing rs with
  | fail => contradiction
  | done => exact h
  | ask q k ih =>
    simp [capture,Option.bind_eq_some_iff,Option.map_eq_some_iff] at h
    obtain ⟨v,_,_,rest,hk,rfl,rfl⟩ := h
    have both : w' q = some v ∧ valid w' rest = true := by simpa [valid] using hit
    simp [capture,both.1,ih v hk both.2]

theorem usable {w w' t x rs} (h : capture w (t : Task α) = some (x,rs))
    (hit : valid w' rs = true) : run w' t = some x := by
  rw [← agreement, replay h hit]; rfl

-- Even identical filenames cannot hide a different association. Follow
-- the binding at the point of use, recording both observations.
def resource (path name : String) : Task (Option Bytes) :=
  .ask (.binding path) fun
    | .missing => .done none
    | .resolved dir => .ask (.file dir name) fun
      | .missing => .done none
      | .data bytes => .done (some bytes)
      | _ => .fail
    | _ => .fail

theorem bound {w p n b} :
    run w (resource p n) = some (some b) ↔
      ∃ dir, w (.binding p) = some (.resolved dir) ∧ w (.file dir n) = some (.data b) := by
  simp [resource,run,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨v,hv,h⟩
    cases v with
    | resolved d =>
      refine ⟨d,hv,?_⟩
      simp [run,Option.bind_eq_some_iff] at h
      obtain ⟨x,a,b'⟩ := h
      cases x <;> simp_all [run]
    | _ => simp [run] at h
  · rintro ⟨d,h,f⟩
    exact ⟨.resolved d,h,by simp [run,f]⟩
end ThorShipReads
