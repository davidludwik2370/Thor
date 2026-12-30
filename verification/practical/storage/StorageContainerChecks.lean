import StorageBuilder
import StorageArena
import StorageTickets
import StorageSets
import StorageGraphChecks

namespace Practical.Storage.ContainerChecks
open PartC Production.Standard.General.Lifetime
open Production hiding Route
open Production.Standard.General hiding origin
open Resolved.Core.Transfer.Lists
open Practical.Storage.Checks
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3500000

def blank : State := ⟨payload.2,none,Space.vacant,[]⟩

-- Exercise the real attempt function. The row survives the failed
-- reserve, changes title only on success, and starts at index zero.
theorem retry :
    ∃ k, Builder.Prefix blank [payload.1] k ∧ k.valid ∧
      ¬row.current k.heap ∧ active k.heap (title binder [] (Standard.Flow.successor payload.1 7)) ∧
      physical (Standard.Flow.successor payload.1 7) = some (cell k.block 0) ∧
      k.rows[1]? = none := by
  have valid : blank.valid := initial _
  have incoming : Incoming blank.heap blank.outer blank.rows payload.1 :=
    ⟨Standard.Flow.endableIff.mp (by decide +kernel),by decide +kernel,by decide +kernel,
      by simp [Space.apart,blank],by simp [blank]⟩
  have ok (answer : Option Nat) : Allowed blank answer := by
    refine ⟨by decide +kernel,?_⟩
    intro _ key _
    refine ⟨by simp [Space.Accessible,blank],?_,?_⟩
    · simp [Fresh,blank,payload,claim,start]
    · simp [freeOfLoans,blank,payload,claim,start]
  have no := refused valid (by decide +kernel) payload.1
  rcases Builder.next valid incoming (ok (some 4)) with miss|⟨k,t,yes,post,ticket,eq,lost⟩
  · cases miss.2.1
  have t7 : t = 7 := Option.some.inj ticket.symm
  subst t
  have run : Builder.Prefix blank [payload.1] k :=
    .push incoming (ok none) no (.push incoming (ok (some 4)) yes (.done _))
  have index : k.rows[0]? = some (Standard.Flow.successor payload.1 7) := by rw [eq];rfl
  have fact := Builder.prefix_slot run valid index binder []
  exact ⟨k,run,post.1,(lost row ⟨rfl,rfl⟩ rfl).1,fact.2.2.1,fact.2.1,by rw [eq];rfl⟩

def regions := Standard.Arena.retain (Standard.Arena.install [] site 1 payload.1) outer.1
theorem build_arena : Regions.Builds outer.2 regions [outer.1,payload.1] := by
  have empty : Fresh start := by simp [Fresh,start]
  have one : Space.Grantable start 2 := ⟨empty,by simp [freeOfLoans,start]⟩
  have two : Space.Grantable payload.2 3 := by
    simp [Space.Grantable,Fresh,freeOfLoans,payload,claim,start]
  exact .addBlock (Regions.Builds.refused (.openRegion (.entry empty) site 7 (Pilot.encode 42) one))
    9 bits two

theorem drained :
    let complete := Standard.Arena.after outer.2 (Standard.Arena.owned regions)
    let leaked := Standard.Arena.after outer.2 [outer.1]
    (selected complete row).life (idOf row) = .dead ∧
    (selected complete listRef).life (idOf listRef) = .dead ∧
    (selected leaked row).life (idOf row) = .live := by decide +kernel

def first : VetTickets.Ticket := ⟨1,.strong⟩
def weak : VetTickets.Ticket := ⟨2,.weak⟩
def reader : VetTickets.Ticket := ⟨3,.read⟩
def pins : List VetTickets.Event :=
  [.acquire first .weak,.acquire first .read,.acquire first .write,.release first]
def closed := pins ++ [.acquire weak .strong,.release reader,.release reader,.release weak]

theorem sharing :
    let b := VetTickets.play VetTickets.initial pins
    let endBook := VetTickets.play VetTickets.initial closed
    let gone := Tickets.run payload.1 outer.2 VetTickets.initial closed
    Tickets.run payload.1 outer.2 VetTickets.initial pins = outer.2 ∧
    Tickets.usable b reader false ∧ ¬Tickets.usable b reader true ∧
    ¬Tickets.usable b weak false ∧ b.count .write = 0 ∧ b.count .strong = 0 ∧
    VetTickets.destructions VetTickets.initial closed = 1 ∧ endBook.active = [] ∧
    (selected gone row).life (idOf row) = .dead ∧
    (selected gone listRef).life (idOf listRef) = .live := by decide +kernel

def keyType : Gather.Layout := ⟨GraphChecks.ptrTy,"pointer",8⟩
def key (a : AccessPath) : Gather.Element keyType :=
  ⟨⟨⟨Standard.Graph.pointer a.allocation.base,rfl,rfl⟩,fun _ => none⟩,fun _ => a.epoch⟩
def equivalent (_ _ : Gather.Element keyType) := true
def stored := Source.Raw.Sets.change equivalent false [] (key row)
def duplicate := Source.Raw.Sets.change equivalent false stored (key listRef)
def seen (xs : List (Gather.Element keyType)) := xs.map (fun x => x.stored.contents.raw.references)

-- retained_key
#guard
    seen duplicate = [[(0,payload.1.base)]] ∧
    seen (Source.Raw.Sets.change equivalent true duplicate (key listRef)) = [] ∧
    seen (Source.Raw.Sets.change (fun _ _ => false) false stored (key listRef)) =
      [[(0,payload.1.base)],[(0,outer.1.base)]]

theorem stale :
    ¬Keys.backed (retire outer.2 payload.1.base) (key row).copy ∧
    ¬Keys.backed (Standard.Flow.reissue outer.2 payload.1.base 7) (key row).copy := by
  have liveKey : Keys.backed outer.2 (key row) := by
    intro i r hit
    change (i,r) ∈ [(0,payload.1.base)] at hit
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hit)
    exact ⟨Production.Authority.ownerLive (w := payload.1)
      (Standard.Flow.endableIff.mp (by decide +kernel)),rfl⟩
  have lost := Keys.borrowed_key (i := 0) (r := payload.1.base) (List.mem_singleton_self _) liveKey
  exact ⟨lost.2.1,lost.2.2 7 rfl⟩

def firstCell := (listRef.borrow binder [] 0 8 false).getD listRef
def secondCell := (listRef.borrow binder [] 8 8 false).getD listRef

theorem different_offsets :
    sameAllocation firstCell.allocation.base secondCell.allocation.base ∧
    (∀ db ys x, Keys.inspect outer.2 (fun r => if r = firstCell.allocation.base
      then ys else db r) secondCell x ↔ Keys.inspect (e := keyType) outer.2 db secondCell x) ∧
    (selected (retire outer.2 outer.1.base) firstCell).life (idOf firstCell) = .dead ∧
    (selected (retire outer.2 outer.1.base) secondCell).life (idOf secondCell) = .dead := by
  exact ⟨⟨rfl,rfl⟩,fun db ys x => Keys.separate (a := firstCell) (b := secondCell)
    db ys (by decide +kernel) x,by decide +kernel,by decide +kernel⟩

-- set_algebra
#guard
    let keys : Table.Native.Keys (Gather.Element keyType) := ⟨equivalent,false⟩
    let ys := [key listRef]
    seen (Table.Native.apply keys stored ys true .union) = [[(0,payload.1.base)]] ∧
    seen (Table.Native.apply keys stored ys false .intersection) = [[(0,payload.1.base)]] ∧
    seen (Table.Native.apply keys stored ys true .difference) = [] ∧
    seen (Table.Native.apply keys stored ys false .symmetric) = []

end Practical.Storage.ContainerChecks
