import FnProfile
import CleanupEmit

namespace Practical.CheckedFn.Guards
open PartC Production Production.Standard Production.Standard.General
open Practical.Cleanup Order Program Flow
set_option autoImplicit false

-- Source operations here start at the already evaluated operands.
-- The final condition can be omitted only for a user assertion.
def optional (index : Nat) (rest : Cmd) : Cmd := .flag index true rest .trap
def assertion (m : Profile.Mode) (eval : Cmd) (index : Nat) : Cmd :=
  if m.assertions then .thenDo eval (optional index .skip) else .skip

def allocate (p : Place) (arena limit : Nat) (count : Int) (stride : Nat) (available : Bool) : Cmd :=
  match Profile.reserve limit count stride available with
  | .allocate n => .action (.alloc p arena n)
  | .stop => .trap

def indexed (m : Profile.Mode) (p : Site) (tmp : Nat) (a : Sequence) (i : Int) : Option Cmd := do
  guard m.checked
  match ← Profile.select m p a i with
  | .selected _ =>
    return .action (.read (.temp tmp) ((Calls.position a.count i).toNat * a.stride) a.stride)
  | .trapped _ => return .trap
  | .undefined => none

-- Bind the header before evaluating the index operand. The temporary
-- is compiler-reserved. A rebind of the base cannot replace it.
def keep (src : Place) (tmp : Nat) : Cmd := .action (.bind [some (.temp tmp)] [src])

def readAfter (m : Profile.Mode) (p : Site) (src : Place) (tmp : Nat)
    (effects : Cmd) (a : Sequence) (i : Int) : Option Cmd := do
  return .thenDo (keep src tmp) (.thenDo effects (← indexed m p tmp a i))

variable {m : Profile.Mode} {a b : Sequence} {d : Dialect.Source} {p : Site} {i : Int}
    {s : Program.Store} {v : Handle} {src : Place}

theorem storedHeader (seen : fetch s src = some v) (tmp : Nat) (k) :
    action s k (.bind [some (.temp tmp)] [src]) =
      some (jumpTo k (put s (.temp tmp) v) []) := by
  unfold fetch at seen
  simp [action,assign,List.mapM_cons,seen,placeAll,write,named]

theorem retained (s : Program.Store) (v w : Handle) (n tmp : Nat) :
    fetch (put (put s (.temp tmp) v) (.local n) w) (.temp tmp) = some v := by
  unfold fetch
  rw [apart _ _ _ _ (by simp),stored]

theorem issuedRead (mode : m.dialect p = some d) (on : m.checked)
    (hit : Profile.select m p a i = some (.selected b))
    {tmp} (captured : fetch s (.temp tmp) = some v) (header : v.window = a.backing) :
    let off := (Calls.position a.count i).toNat * a.stride
    v.window.project off a.stride v.window.mutable = some b.backing ∧
    (indexed m p tmp a i).bind (fun c => execute ⟨.run [c] [] [],s,[]⟩ false) =
      some (.load (source (.temp tmp)) v.window off a.stride "bytes"
        (fun _ => ⟨.run [] [] [],s,[]⟩)) := by
  dsimp only
  refine ⟨by rw [header]; exact (Profile.exactWindow mode hit).2.1,?_⟩
  simp [indexed,on,guard,hit,Program.execute,edge,Order.next,action,captured]

theorem bounds (mode : m.dialect p = some d) (fits : a.Fits) (on : m.checked)
    (bad : i < (if d.nativeBounds m.compatible then 0 else -(a.count : Int)) ∨
      (a.count : Int) ≤ i) (tmp) :
    indexed m p tmp a i = some .trap := by
  simp [indexed,on,guard,Profile.protectedRead mode fits on bad]

theorem excluded (off : m.checked = false) (tmp) : indexed m p tmp a i = none := by
  simp [indexed,off,guard,failure]

theorem elided (off : m.assertions = false) (eval index) :
    assertion m eval index = .skip := by simp [assertion,off]

theorem orPanic {idx} (failed : s.flags.lookup idx = some false) (body rest pending stack pick) :
    edge ⟨.run (optional idx body::rest) pending stack,s,[]⟩ pick =
      .advance (.run (.trap::rest) pending stack) := by simp [edge,optional,Order.next,failed]

theorem noContinuation (s : Program.Store) (rest pending outer pick) :
    execute ⟨.run (.trap::rest) pending outer,s,[]⟩ pick =
      some (.stop (.trapped defaultSite "trap")) := rfl

theorem shortage (p a lim n stride) : allocate p a lim n stride false = .trap := by
  simp [allocate,Profile.reserve]

theorem excess {n : Int} {limit stride} (bad : n < 0 ∨ limit < n.toNat * stride) (p arena service) :
    allocate p arena limit n stride service = .trap := by
  have no : ¬(0 ≤ n ∧ n.toNat * stride ≤ limit ∧ service = true) := by omega
  simp [allocate,Profile.reserve,no]

end Practical.CheckedFn.Guards
