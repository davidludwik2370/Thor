import ThorSource

/- Translation validation for the emitted structured-procedure fragment.
   The adapter checks the private optional wrappers and alpha-renames their
   private identifiers. Read allocator captures and deferred releases here,
   *after* lowering. No target ownership annotations are assumed. -/
namespace OdinReplay
open ThorSource VetReplay

def erase : Program → Program
  | .seq a b => .seq (erase a) (erase b)
  | .fork a b => .fork (erase a) (erase b)
  | .scope x b => .scope x (erase b)
  | .unwind x b => .unwind x (erase b)
  | .loop b => .loop (erase b)
  | .transfer x y => .act (.copy x y)
  | .call x y b | .callOwner x y b | .callView x y b => .call x y (erase b)
  | p => p

theorem same_access (p : Program) : bounds (erase p) = bounds p := by
  induction p <;> simp_all [erase,bounds]

-- Require unique captures, matching address and value names, and discharge
-- each capture exactly once. Defer remains at its actual registration site.
def project : Tokens → List Word → List Word → Option Tokens
  | [], _, pending => if pending.isEmpty then some [] else none
  | t::ts, seen, pending => do
    if t == kw "__make" then
      let [40]::[91]::[93]::ty::[44]::n::[41]::rest := ts | none
      let next ← project rest seen pending
      return kw "make"::[40]::[91]::[93]::ty::[44]::n::[41]::kw "or_panic"::next
    if (kw "__cap").isPrefixOf t then
      let [58]::[61]::ctx::[46]::allocator::[59]::cap::[58]::[61]::[38]::v::[59]::rest := ts | none
      guard (ctx == kw "context" && allocator == kw "allocator" && t == v &&
        (kw "__cap").isPrefixOf cap && t == cap ++ kw "_value" && !seen.contains cap)
      return ← project rest (cap::seen) (cap::pending)
    if t == kw "defer" then
      if let [123]::runtime::[46]::cleanup::[40]::[38]::x::[44]::cap::[94]::[41]::[125]::rest := ts then
        guard (runtime == kw "__scoped" && cleanup == kw "cleanup" && pending.contains cap)
        let next ← project rest seen (pending.erase cap)
        return t::kw "delete"::[40]::x::[41]::next
    guard (t != [64] && t != [126] && t != kw "or_panic")
    return t::(← project ts seen pending)

-- A transfer must still be a call to the identity body in the output.
-- Only after that structural check is its physical effect a header copy.
def emitted : Program → Program
  | .seq a b => .seq (emitted a) (emitted b)
  | .fork a b => .fork (emitted a) (emitted b)
  | .scope x b => .scope x (emitted b)
  | .unwind x b => .unwind x (emitted b)
  | .loop b => .loop (emitted b)
  | .transfer x y => .call x y (.result 0)
  | .call x y b | .callOwner x y b | .callView x y b => .call x y (emitted b)
  | p => p

def read (raw : Word) : Option Program := do
  let pkg::name::[59]::body := skip (← project (scan raw [] []) [] []) | none
  guard (pkg == kw "package" && name == kw "main")
  let ps ← declarations 1024 body []
  let entry ← ps.find? (·.name == kw "main")
  let (p,_) ← sequenceOf ps 1024 {} entry.body
  return p

def agrees (p : Program) (out : Word) : Bool :=
  decide (read out = some (emitted p)) && checks (erase p) &&
    VetSource.clean (bounds (emitted p))

def Preserved (src out : Word) : Prop :=
  ∃ p q, translate src = some p ∧ read out = some q ∧ q = emitted p ∧
    (bounds q).Pre {} (fun t _ => VetSource.NoLeak t) ∧
    bounds (erase p) = bounds p ∧ Guarantee p ∧ Guarantee (erase p)

theorem preservation {src out p} (input : translate src = some p) (ok : Guarantee p)
    (same : agrees p out = true) : Preserved src out := by
  simp only [agrees,Bool.and_eq_true,decide_eq_true_eq] at same
  have checked : accept (erase p) true false true false = true := same.1.2
  exact ⟨p,emitted p,input,same.1.1,rfl,VetSource.clean_of_check _ same.2,
    same_access p,ok,(verified _ checked).2.2.2⟩

end OdinReplay
