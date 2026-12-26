import P3CacheErasure
import P3CacheTests

namespace Production.Extraction.Sequence.Cases
open PartC Native Standard.Provision
open Replay.Cases (unitKey lookup decode accepted observed)
open ThorInput (Bytes)
set_option autoImplicit false

-- The mock command ignores both answers and has the same status either
-- way. An internal step separates two requests for the same key and slot.
def hit (writes : List Edit := []) : Lookup :=
  ⟨writes,"unit",unitKey,Replay.recorded observed⟩

def both (b : Option Bytes) : Log := [(hit [],some [7]),(hit [],b)]

def host (b : Option Bytes) : Host where
  State := Nat
  rust _ _ _ := some ⟨1,[]⟩
  start _ := 0
  step
    | 0 => .memo (hit []) (some [7]) (fun _ => 1)
    | 1 => .next none 2
    | 2 => .memo (hit []) b (fun _ => 3)
    | _ => .exit 0 none
  execute _ _ _ _ := False
  resume _ _ _ _ := False

theorem fixture (b) (a : Attempt) (x : Input) : Common (host b) a x (both b) := by
  apply sharing
  refine ⟨[1],rfl,?_⟩
  let state := fun (n : Nat) => Monitor.mk (h := host b) (expected (initial Revision.sources a x [1])) n
  refine Path.query (cpu := (host b).processor) (resume := fun _ => state 1) rfl ?_
  refine Path.internal (cpu := (host b).processor) (next := state 2) (e := none) rfl ?_
  refine Path.query (cpu := (host b).processor) (resume := fun _ => state 3) rfl ?_
  exact .endRun (status := 0) (out := none) rfl

def codec : Codec := ⟨lookup,decode⟩

theorem original (a : Attempt) (x : Input) :
    Accounted (host (some [7])).direct codec a x := by
  rw [(fixture _ a x).ordinary,ReplayLog,independent (c := codec) accepted]
  simp only [both,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨rfl,rfl⟩

theorem ignored {b} (stale : b ≠ some [7]) (a : Attempt) (x : Input) :
    ¬Accounted (host b).processor codec a x := by
  intro ok
  have all := ((fixture b a x).fresh codec accepted).mp ok
  exact stale (all _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

-- No choice of dependency computation and valid decoder can justify
-- two different replies for these equal queries, even on the raw host.
theorem impossible {b} (stale : b ≠ some [7]) (a : Attempt) (x : Input) :
    ¬∃ c : Codec, Replay.Local c.program c.decoder ∧ Accounted (host b).direct c a x := by
  rintro ⟨c,valid,ok⟩
  have clean := (fixture b a x).correct valid ok
  have first : (hit [],some [7]) ∈ both b := List.mem_cons_self ..
  have second : (hit [],b) ∈ both b := List.mem_cons_of_mem _ (List.mem_cons_self ..)
  exact stale (sameInput clean clean second first rfl rfl)

-- Staging to an unrelated slot and a read the task never asks about
-- have no bearing on this response.
def moved : Lookup :=
  ⟨[.evict "old"],"other",unitKey,Replay.recorded ((.file "/x" "b",.data [3])::observed)⟩

theorem movedValue (r : Option Bytes) (ok : Fresh codec [(moved,r)]) : r = some [7] := by
  have one : Fresh codec [(hit [],some [7])] := by
    intro e member
    rw [List.mem_singleton.mp member]
    rfl
  have head : (hit [],some [7]) ∈ [(hit [],some [7])] := List.mem_singleton_self _
  have next : (moved,r) ∈ [(moved,r)] := List.mem_singleton_self _
  obtain ⟨rs,reads,replay⟩ := relevant one ok head next rfl rfl
  have exactReads : rs = observed :=
    congrArg Prod.snd (Option.some.inj (reads.symm.trans (show
      ThorShipReads.capture (hit []).world (codec.program unitKey) = some ([7],observed) from rfl)))
  subst rs
  exact (replay rfl).1

theorem cannotDrop (a : Attempt) (x : Input) :
    ¬Issued (host (some [7])).direct a x [(hit [],some [7])] := by
  intro shortened
  have eq := (fixture (some [7]) a x).only _ shortened
  have lengths := congrArg List.length eq
  contradiction

-- Use an intentionally permissive decoder to expose the exact write
-- boundary. A well-formed codec would recompute the original value.
def permissive : Codec := ⟨lookup,fun raw => some (unitKey,raw,observed)⟩
def race (a : Attempt) : Attempt :=
  {a with
    past := Replay.packetHistory [7]
    concurrent := fun n => if n = 1 then Replay.packetHistory [9] else []}

example (a : Attempt) : ReplayLog permissive (race a) (both (some [9])) :=
  ⟨rfl,rfl,True.intro⟩
example (a : Attempt) : ¬ReplayLog permissive (race a) (both (some [7])) := by
  intro ok
  have bad : (some [7] : Option Bytes) = some [9] := ok.2.1
  contradiction
example (a : Attempt) : ReplayLog permissive (race a)
    [(hit [],some [7]),(hit (.restart :: Replay.packetHistory [3]),some [3])] :=
  ⟨rfl,rfl,True.intro⟩
example (a : Attempt) : ReplayLog permissive (race a)
    [(hit [],some [7]),(hit [.beginWrite "unit" 8,.chunk 8 [5],.restart,.commit "unit" 8],some [9])] :=
  ⟨rfl,rfl,True.intro⟩

end Production.Extraction.Sequence.Cases
