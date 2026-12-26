import P3Emission
import P3Input

/- A resource dependency records a planned native link and its backing
   observation, or an observed directory listing. The destination is in
   the proposed namespace, never a read of an old output directory. Byte
   snapshots of generated code and replacements belong to pieces/helpers.
   Only physical backing inputs are queried by the built-in emitter. -/
namespace Production.Publication.Resources
open PartC
open ThorShipReads (World Query Value Trace capture run valid)
open ThorInput (Bytes)
set_option autoImplicit false

inductive Dependency where
  | listing (dir : String) (members : List String)
  | link (destination dir leaf : String) (expected : Bytes)
  deriving DecidableEq, Repr

def Dependency.read : Dependency → Query × ThorShipReads.Value
  | .listing dir names => (.listing dir,.members names)
  | .link _ dir name bytes => (.file dir name,.data bytes)

def Dependency.entry : Dependency → Option (String × Bytes)
  | .listing .. => none
  | .link dest _ _ bs => some (dest,bs)

abbrev Plan := List Dependency

def encode : Plan → Trace
  | [] => []
  | .listing dir names::rest => (.listing dir,.members names)::encode rest
  | .link target dir file bs::rest =>
    (.binding target,.resolved (Origins.key dir file))::(.file dir file,.data bs)::encode rest

def decode : Trace → Option Plan
  | [] => some []
  | (.listing dir,.members names)::rest => (decode rest).map (.listing dir names :: ·)
  | (.binding target,.resolved key)::(.file dir file,.data bs)::rest =>
    if key = Origins.key dir file then (decode rest).map (.link target dir file bs :: ·) else none
  | _ => none

theorem roundTrip (d : Plan) : decode (encode d) = some d := by
  induction d with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [encode,decode,ih]

theorem canonical {log : Trace} {ds} (ok : decode log = some ds) : encode ds = log := by
  induction log using decode.induct generalizing ds with
  | case1 => cases ok; rfl
  | case2 dir names rest ih =>
    rw [decode] at ok
    obtain ⟨ys,t,rfl⟩ := Option.map_eq_some_iff.mp ok
    rw [encode,ih t]
  | case3 =>
    rw [decode] at ok
    split at ok
    · rename_i ih eq
      obtain ⟨ys,t,rfl⟩ := Option.map_eq_some_iff.mp ok
      rw [encode,← eq,ih t]
    · contradiction
  | case4 => rename_i no; rw [decode,ite_eq_right no] at ok; contradiction
  | case5 => rw [decode] at ok <;> first | assumption | contradiction

def journal (d : Plan) : Trace := d.map Dependency.read
def visible (d : Plan) : Tree := d.filterMap Dependency.entry

-- Read the physical directory or file again, in dependency order.
-- A changed response is not usable as a new answer to an old plan.
-- A returned file carries the bytes of this read.
def fetch : Plan → ThorShipReads.Task Tree
  | [] => .done []
  | .listing dir names::tail =>
    .ask (.listing dir) fun
      | .members now => if now = names then fetch tail else .fail
      | _ => .fail
  | .link dest dir leaf bs::tail =>
    .ask (.file dir leaf) fun
      | .data now => if now = bs then
          ThorShipReads.bind (fetch tail) fun rest => .done ((dest,now)::rest)
        else .fail
      | _ => .fail

def assets (l : Lowered) : ThorShipReads.Task Tree :=
  match decode l.dependencies with
  | none => .fail
  | some ds => fetch ds

end Production.Publication.Resources
