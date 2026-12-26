import ThorExprReplay
import ThorIndexPublish

namespace ThorExprDelivery
open ThorInput ThorEvaluation ThorExprScope ThorExprCapture ThorIndexProduction
open ThorIndexFrontend (Wire)
open ThorIndexArena (snapshot Cached)
open ThorIndexCache (Request)
open ThorIndexPublish (Domain Files Disk History publish)

open ThorExprReplay

-- Any occurrence reader that resolves the same symbol stream provides
-- the same frame. Source nodes, cache offsets and other payloads need not
-- be numerically equal across the two readers.
def Bound (t : Term) (xs : List (Nat × Nat)) := xs.map Prod.fst = free t

theorem agreement {t xs} (h : Bound t xs) :
    (ThorExprNative.native xs).map Prod.fst = layout (free t) := by
  rw [ThorExprNative.layoutOf,h]

def replay (cfg : Options) (store : Store) (make : Request → Bytes)
    (reader : Bytes → Option Wire) (src : Bytes) :=
  nodes cfg (fun text => rawRead store cfg.enabled make reader (request cfg text)) src

theorem restored {cfg : Options} {store make reader src w}
    (wire : reader (make (request cfg src)) = some w)
    (roundtrip : ThorIndexArena.read (ThorIndexArena.write w) = some (snapshot w)) :
    replay cfg store make reader src = some (snapshot w) := by
  unfold replay
  rw [same_stdout]
  exact unchanged cfg wire roundtrip

theorem cache {cfg : Options} {store make reader src w t}
    (wire : reader (make (request cfg src)) = some w)
    (roundtrip : ThorIndexArena.read (ThorIndexArena.write w) = some (snapshot w))
    (resolveUses : List Cached → List (Nat × Nat))
    (links : Bound t (resolveUses (snapshot w))) :
    (replay cfg store make reader src).map
        (fun ns => (ThorExprNative.native (resolveUses ns)).map Prod.fst) =
      some (layout (free t)) := by
  rw [restored wire roundtrip,Option.map_some,agreement links]

theorem delivered {src path salt dst} {scope : Domain} {disk : Disk}
    (history : History scope disk) (files : Files) (file : Bytes)
    (inside : scope file = true) (entry : files file = ThorExprReplay.produce src path salt)
    (read : (publish disk files).files file = some dst) :
    Certificate src dst path salt := by
  rw [(ThorIndexPublish.retry history files).2 file inside,entry] at read
  exact checked (decide_eq_true read)

end ThorExprDelivery
