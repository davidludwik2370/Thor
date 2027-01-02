import HChecks
import HLinked

namespace Practical.Hardening.ReturnChecks
open Practical.Hardening Practical.Hardening.Controls
set_option autoImplicit false

def clean : Returns.Path :=
  ⟨[.create 4,.create 5,.use (.copy 6 4)], [.drop 5,.inspect 5],
   [some 6,none], [.copy 2 0,.inspect 2], [some 2]⟩

def siteWith (ps : List Returns.Path) (stops : List (List Execution.Op) := []) : Linked.Call :=
  ⟨initial, [], .literal (some 0), [true,false],
    fun k => if k = 0 then some ⟨ps,stops⟩ else none⟩

def ok (p : Returns.Path) := Cache.siteOK (Linked.site (siteWith [p]))

theorem forwardAlias : ok clean = true := by decide +kernel
theorem releaseAlias : ok {clean with caller := [.copy 2 0,.drop 2], send := []} = true :=
  by decide +kernel
theorem lateRebind : ok {clean with pending := [.drop 5,.copy 6 1]} = true := by decide +kernel
theorem lateDeath : ok {clean with pending := [.drop 4,.drop 5]} = false := by decide +kernel
theorem lateRead : ok {clean with pending := [.inspect 5,.drop 5]} = false := by decide +kernel
theorem lostLocal : ok {clean with pending := []} = false := by decide +kernel
theorem lostDuringDrop : ok {clean with pending := [.grow 5 true]} = false := by decide +kernel
theorem lostBeforeReturn : ok {clean with body := .create 4 :: clean.body} = false := by decide +kernel
theorem copiedBorrow : ok {clean with body := .use (.copy 3 1) :: .use (.drop 3) :: clean.body}
    = false := by decide +kernel
theorem retainedBorrow : ok {clean with pending := .grow 1 false :: clean.pending} = false :=
  by decide +kernel
theorem readBorrow : ok {clean with caller := [.inspect 1,.copy 2 0]} = true := by decide +kernel
theorem staleCaller : ok {clean with caller := [.copy 2 0,.drop 0,.inspect 2],send := []}
    = false := by decide +kernel
theorem renewed : ok {clean with caller := [.grow 0 true,.copy 2 0]} = true := by decide +kernel
theorem lostSuccessor : ok {clean with caller := [.grow 0 true],send := []} = false := by decide +kernel
theorem oldAlias : ok {clean with caller := [.copy 2 0,.grow 0 true]} = false := by decide +kernel
theorem twice : ok {clean with send := [some 0,some 2]} = false := by decide +kernel
theorem releasedTwice : ok {clean with caller := [.copy 2 0,.drop 0,.drop 2],send := []} = false :=
  by decide +kernel
theorem borrowedSend : ok {clean with send := [some 1,some 2]} = false := by decide +kernel
theorem wrongShape : ok {clean with output := [none,some 6]} = false := by decide +kernel

-- Checking the ledger alone cannot establish the provenance of a release.
def lost := {clean with caller := [], send := []}
theorem inventedReceipt :
    Dispatch.acceptable [true,false] {Returns.record initial lost with released := [2]} = true ∧
    ok lost = false := by decide +kernel

def opposite := {clean with output := [some 5,none], pending := [.drop 6]}
theorem splitExits : Cache.siteOK (Linked.site (siteWith [clean,opposite])) = true := by decide +kernel
theorem splitLeak : Cache.siteOK (Linked.site (siteWith [clean,lost])) = false := by decide +kernel
theorem stop : Cache.siteOK (Linked.site (siteWith [clean] [[.create 4,.use (.inspect 4)]]))
    = true := by decide +kernel
theorem staleStop : Cache.siteOK (Linked.site (siteWith [clean]
    [[.create 4,.use (.drop 4),.use (.inspect 4)]])) = false := by decide +kernel
theorem missingNormal : Cache.siteOK (Linked.site (siteWith [] [[]])) = false := by decide +kernel
theorem missingArm : Cache.siteOK (Linked.site {siteWith [clean] with
    target := .choose (.literal (some 0)) (.literal (some 1))}) = false := by decide +kernel
theorem nilArm : Cache.siteOK (Linked.site {siteWith [clean] with
    target := .choose (.literal (some 0)) (.literal none)}) = false := by decide +kernel

-- A mixed return writes only header positions 0 and 2. Position 1 still
-- denotes the caller's original borrowed header in the header namespace.
def pair : Returns.Path :=
  ⟨[.create 4,.create 5],[],[some 5,none,some 4],
    [.copy 3 0,.drop 2,.inspect 1],[none,some 3]⟩

def mixed (p : Returns.Path) :=
  Cache.siteOK (Linked.site {siteWith [p] with shape := [true,false,true]})

theorem order : Returns.saved initial pair = [some 3,none,some 2] ∧
    (Returns.record initial pair).released = [2] ∧
    (Returns.record initial pair).forwarded = [3] ∧ mixed pair = true := by decide +kernel
theorem bothForwarded : mixed {pair with caller := [], send := [some 2,some 0]} = true :=
  by decide +kernel
theorem bothReleased : mixed {pair with caller := [.drop 0,.drop 2],send := []} = true :=
  by decide +kernel
theorem duplicateSource : mixed {pair with
    output := [some 4,none,some 4], pending := [.drop 5]} = false := by decide +kernel
theorem lostSecond : mixed {pair with caller := [.copy 3 0]} = false := by decide +kernel
theorem staleSecond : mixed {pair with send := [some 2,some 3]} = false := by decide +kernel
theorem scalarBorrow : mixed {pair with caller := [.drop 1,.drop 2,.copy 3 0]} = false :=
  by decide +kernel
theorem reusedCell :
    let p := {pair with caller := [.drop 2,.grow 0 true,.copy 3 0]}
    (Returns.record initial p).released = [2,3] ∧
    (Returns.record initial p).forwarded = [] ∧
    Returns.sent initial p = [none,some 4] ∧ mixed p = true := by decide +kernel

-- Exhibit an actual instance of the universal result and exercise the
-- linked decision through a cache hit and a changed dependency.
theorem validEntry : Storage.Valid initial := by
  exact ⟨fun i => Nat.mod_lt i (by decide), fun _ h => of_decide_eq_true h⟩

theorem verifiedSplit : Linked.Verified (siteWith [clean,opposite]) :=
  Linked.selectedPaths validEntry splitExits

def request : Linked.Request where
  graph := editedInputs.graph
  calls := fun _ _ => .ask dep fun mode =>
    .done fun _ => siteWith [clean,if mode == .missing then opposite else lost]

def replayPaths (w : ThorShipReads.World) :=
  Cache.resume (Cache.program (Linked.lower request)) []
    [.write 0 key before true,.interrupt,.relocate 1 0] 1 key w

theorem cachedSplit : replayPaths before = some (true,true) := by decide +kernel
theorem changedExit : replayPaths after = some (false,false) := by decide +kernel
theorem missingRead : replayPaths (fun q => if q = dep then none else before q) = none :=
  by decide +kernel

end Practical.Hardening.ReturnChecks
