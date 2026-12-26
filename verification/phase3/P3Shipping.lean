import P3Extent
import P3Publish

namespace Production.Shipping
open PartC Publication Delivery
set_option autoImplicit false

-- The print and send claims in the register follow from the actual
-- machines and a separate proof of how the request was decoded. Neither
-- grant of access to a process result nor a successful test suffices.
theorem originToLaunch {assets api a x} {r : Production.Route}
    (assembledOK : execute (emitter assets) a r.translated = .done r.emitted)
    (published : execute (sender api) a r.emitted = .done r.delivered)
    (cmd : (api.request a.platform r.emitted).1.action = .transpile ↔ generation x) :
    Extent.printed r ∧ Extent.handedOff x r.delivered ∧
    (∀ k v, (k,v) ∈ r.translated.helpers →
      lookupHelper k (r.emitted.files ++ r.emitted.resources) = some v ∧
      (generation x → lookupHelper k r.delivered.files = some v) ∧
      (¬ generation x → ∃ c tail,
        r.delivered.launches = (c,r.emitted.files ++ r.emitted.resources)::tail)) := by
  obtain ⟨prepared,_⟩ := emitted assembledOK
  obtain ⟨ran,host,_,names,last⟩ := deliveredResult published
  have unique := (noCollision prepared).1
  unfold sameNames at names
  refine ⟨⟨prepared,host,helpers prepared⟩,⟨by rwa [names],?_⟩,?_⟩
  · split at last
    · rename_i raw
      exact (ite_eq_left (show x.argv.head? = some "transpile" from cmd.mp raw)).symm ▸ last.1
    · rename_i check
      rw [ite_eq_right (show x.argv.head? ≠ some "transpile" from mt cmd.mpr check)]
      exact last
  · intro k v mem
    have present := helpers prepared k v mem
    refine ⟨present,?_,?_⟩
    · intro raw
      rw [ite_eq_left (cmd.mpr raw)] at last
      rw [last.2]; exact present
    · intro check
      unfold Launched at ran
      split at ran
      · rename_i absent
        exact (check (cmd.mp ((ThorShipCall.noBackend ..).mp absent))).elim
      · obtain ⟨more,head⟩ := initialRevision ran
        exact ⟨_,more,head⟩

end Production.Shipping
