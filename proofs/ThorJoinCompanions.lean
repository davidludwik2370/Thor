import ThorJoinShared
import ThorCertificate

/- Auxiliary observations are downstream of source selection and
   publication. A successful check on one image cannot be used to
   certify another. No certificate or vet verdict is a driver input. -/
namespace ThorJoinCompanions

open ThorShipBoundary (compile readback)
open ThorShipInput (Request snapshot)
open ThorShipStore (fetch)
open ThorShipReads (run)
open ThorFrontDiscovery (Image Entry)
open ThorShipPublish (names emit image)
open ThorIndexPublish (publish)
open ThorPrintBoundary (project)
open ThorJoinShared (lower Body)

-- Use exact bytes here. Native digests, JSON readers and normalized
-- token locations must still implement this projection faithfully.
abbrev Identity := (List Entry × List Entry) × (List (String × String) × String) × (String × Bool)
def identify (x : Image) : Identity :=
  ((x.disk,x.overlay),(x.collections,x.system),x.arch,x.testing)

theorem injective {x y} : identify x = identify y ↔ x = y := by
  cases x; cases y; simp [identify,and_assoc]

-- Request, certificate schema, compile-time mode, check profile and
-- supporting artifacts selected by the checker (including tool identity).
abbrev Context := Request × (String × String × String) × List (String × ThorInput.Bytes)
abbrev Stamp := Context × Identity × Identity
def stamp (r : Context) (src dst : Image) : Stamp := (r,identify src,identify dst)

theorem exact {r r' a b a' b'} :
    stamp r a b = stamp r' a' b' ↔ r = r' ∧ a = a' ∧ b = b' := by
  simp [stamp,injective]

abbrev Reader := Context → Image → Image → Option (List ThorLink.Bundle)
def replay (reader : Reader) (r : Context) (x y : Image) (id : Stamp)
    (ws : List ThorCertificate.Witness) : Option (List ThorLink.Bundle) := do
  guard (id.1 = r)
  guard (id.2.1 = identify x)
  guard (id.2.2 = identify y)
  let us ← reader r x y
  guard (ThorCertificate.validate us ws)
  return us

theorem accepted {reader r x y id ws us} :
    replay reader r x y id ws = some us ↔
      id = stamp r x y ∧ reader r x y = some us ∧ ThorCertificate.validate us ws := by
  rcases id with ⟨a,b,c⟩
  simp [replay,Option.bind_eq_some_iff,guard,stamp,and_assoc]

-- Observe the image read back after publication. The reader has no
-- access to the proposed witness positions or the old compiler packet.
theorem covered {cfg origin fs aux d r reader old src dst ws us}
    (nd : (names (emit origin fs ++ aux)).Nodup)
    (ok : ((readback cfg (publish d (image (emit origin fs ++ aux))) fs).bind
      fun actual => replay reader r cfg actual (stamp old src dst) ws) = some us) :
    old = r ∧ src = cfg ∧ dst = project cfg origin fs ∧
    reader r cfg dst = some us ∧ ws.length = us.length ∧
    ∀ p ∈ us.zip ws, p.2 = ThorCertificate.expected p.1 ∧ ThorCertificate.agrees p.1 p.2 := by
  rw [ThorShipBoundary.read cfg d nd] at ok
  change replay reader r cfg (project cfg origin fs) (stamp old src dst) ws = some us at ok
  obtain ⟨key,current,valid⟩ := accepted.mp ok
  obtain ⟨rfl,rfl,rfl⟩ := exact.mp key
  exact ⟨rfl,rfl,rfl,current,ThorCertificate.complete valid⟩

-- After migration, strip-semicolon or vet edits, the follow-up command
-- must observe the current inputs, even with the original key and slot.
-- An informational verdict can never replace a mandatory rejection.
theorem recheck {requests dirs config} (body : Body S E) (es i k w) :
    fetch (compile requests dirs (lower true config body)) es i k w =
    (run w (snapshot (requests k) (dirs k))).bind (fun img =>
      (run w (lower false config body k img)).bind fun out => some (img,out)) := by
  rw [ThorShipStore.fresh,ThorJoinShared.same]
  simp [compile,ThorShipReads.chain,run]

theorem edited {requests dirs config} (body : Body S E) (es i k w old out)
    (changed : run w (snapshot (requests k) (dirs k)) ≠ some old) :
    fetch (compile requests dirs (lower true config body)) es i k w ≠ some (old,out) :=
  fun hit => changed (ThorShipBoundary.cold.mp hit).1

end ThorJoinCompanions
