import OwnEffects

namespace Practical.Own.Witness
set_option autoImplicit false
open Life

def arm (kept chosen : Nat) (view := false) : Path :=
  ⟨fun o => if o > 1 then absent else if o == kept then live else dead, some chosen, view⟩
def keepA := snapshot (arm 0 0)
def keepB := snapshot (arm 1 1)
def stale := snapshot (arm 1 0)
def all := fun (_ : Owner) => true
def union := widen all
def leftRight := union keepA keepB
def apart := fun (_ _ : Facts) => true

-- A selected header may be read even though the other branch freed its
-- owner. Reading an independent sibling or ending either owner is different.
theorem permissions :
    leftRight.permits 0 ∧ leftRight.permits 1 ∧
    leftRight.whole 0 = false ∧ leftRight.whole 1 = false ∧
    (union keepA stale).permits 0 = false ∧
    (union stale keepA).permits 0 = false ∧
    (Facts.kill 0 leftRight).permits 0 = false ∧
    (Facts.kill 0 leftRight).permits 1 ∧
    keepA.project.permits 0 ∧ keepA.project.whole 0 = false ∧
    (union keepA {keepB with unknown := true}).permits 0 = false := by decide +kernel

def hidden := snapshot {arm 0 0 with chosen := none}
def missing := snapshot ⟨fun _ => absent,none,false⟩
def saturated := {keepA with version := fun _ => limit}

theorem distinctions :
    (union keepA hidden).conditional 0 ∧ (union keepA hidden).whole 0 = false ∧
    (union keepA missing).whole 0 ∧ (union keepA missing).life 0 absent ∧
    (union saturated keepB).stamped 0 = false ∧
    (union {keepA with version := fun _ => limit - 1} keepB).stamped 0 ∧
    (Facts.kill 0 (union {keepA with version := fun _ => limit - 1} keepB)).stamped 0 = false ∧
    (Facts.kill 0 {saturated with ticket := fun _ => some limit}).stamped 0 := by decide +kernel

def triple := Slots.add union apart (.two keepA keepB) stale
def acceptsBoth (f : Facts) := f.permits 0 && f.permits 1
def pairOk : Slots Facts → Bool
  | .empty => true
  | .one a => acceptsBoth a
  | .two a b => acceptsBoth a && acceptsBoth b

theorem dropped_third :
    pairOk (.two keepA keepB) ∧ pairOk triple = false ∧
    keepA.whole 0 ∧ keepB.whole 1 ∧ (union keepA keepB).whole 0 = false := by decide +kernel

def runBody (i : Nat) (v : Facts) : List (Exit Facts) :=
  if i == 0 then [⟨.next,11,[],v⟩,⟨.continueAt 1,12,[],stale⟩,⟨.breakAt 2,13,[],v⟩]
  else [⟨.ret,14,[5],v⟩,⟨.ret,14,[6],v⟩,⟨.breakAt 1,15,[],v⟩]

def ids (p : Plan Facts) := p.exits.map (fun e => (e.key,e.state.permits 0))

local instance : DecidableEq Key := inferInstanceAs (DecidableEq (Control × Option (Nat × List Nat)))

theorem loop_edges :
    ids (scan 1 runBody union 0 0 keepA) = [((.next,none),true)] ∧
    ids (scan 1 runBody union 1 0 keepA) =
      [((.next,none),true),((.next,none),false),((.breakAt 2,none),true)] ∧
    ids (scan 1 runBody union 2 0 keepA) =
      [((.breakAt 2,none),true),((.ret,some (14,[5])),false),
       ((.ret,some (14,[6])),false),((.next,none),false)] ∧
    (scan 1 runBody union 2 0 keepA).heads.length = 2 ∧
    (scan 1 runBody union 2 0 keepA).exits.head?.map (·.state.permits 0) = some true := by
  decide +kernel

def cleanup (x : Nat) (ns : List Nat) := ns ++ [x]
def deferCase (c : Control) : Raw (List Nat) := ⟨⟨c,2,[7],[]⟩,[1,2]⟩
def finished (o : Owner) :=
  (unwind Facts.kill ⟨⟨.ret,1,[],keepA⟩,[o]⟩).state

theorem cleanup_order :
    (unwind cleanup (deferCase .ret)).state = [2,1] ∧
    (unwind cleanup (deferCase .ret)).pending = [7] ∧
    (unwind cleanup (deferCase (.continueAt 2))).state ≠ [1,2] ∧
    (unwind cleanup (deferCase (.breakAt 2))).state = [2,1] ∧
    (unwind cleanup (deferCase .stop)).state = [] ∧
    keepA.whole 0 ∧ (finished 0).whole 0 = false ∧ (finished 1).whole 0 := by decide +kernel

-- Fabricating a selected header with no path coverage, certifying a dead
-- owner or postdating a token would make the permission test alone unsound.
def forged := {stale with ticket := fun _ => some 0}
def future := {stale with ticket := fun _ => some 1}

theorem invalid_evidence :
    missing.permits 0 ∧ ¬Covers missing (arm 1 0) ∧
    forged.permits 0 ∧ ¬Covers forged (arm 1 0) ∧
    (Facts.kill 0 future).stamped 0 ∧ ¬InOrder future := by
  refine ⟨by decide,?_,by decide,?_,by decide,?_⟩
  · exact fun h => absurd (h.refs 0 rfl) (by decide)
  · exact fun h => absurd (h.certified 0 rfl rfl) (by decide)
  · exact fun h => absurd (h.2 0 1 rfl) (by decide)

end Practical.Own.Witness
