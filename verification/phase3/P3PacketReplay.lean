import P3Witness

/- The unrestricted history in the theorem has a consequence even
   for cache entries never queried by an invocation. Test the actual
   decoder and dependency computation on the candidate bytes. No
   filtering, replacement or added check in the production decoder. -/
namespace Production.Extraction.Replay
open PartC Scaffold Journal
open ThorShipReads (Trace World capture valid)
open ThorShipStore (Packet Program Origin)
open ThorInput (Bytes)
set_option autoImplicit false

-- Only reads represented in the packet are supplied. A missing file
-- is data. A query absent from the trace has no response.
def recorded (reads : Trace) : World := fun q => reads.lookup q

theorem consistent {w : World} {rs : Trace} (ok : valid w rs) :
    valid (recorded rs) rs := by
  apply ThorShipReads.observed.mpr
  intro q v member
  obtain ⟨value,hit⟩ : ∃ v, rs.lookup q = some v :=
    Option.isSome_iff_exists.mp (List.lookup_isSome_iff.mpr ⟨(q,v),member,by simp⟩)
  have recordedValue : (q,value) ∈ rs := by
    obtain ⟨left,right,eq,_⟩ := List.lookup_eq_some_iff.mp hit
    rw [eq]; simp
  have same := (ThorShipReads.observed.mp ok _ _ recordedValue).symm.trans
    (ThorShipReads.observed.mp ok _ _ member)
  exact hit.trans same

variable {α : Type}

def validPacket (p : ThorShipStore.Program α) (entry : Packet α) :=
  capture (recorded entry.2.2) (p entry.1) = some entry.2

theorem recover {p : ThorShipStore.Program α} {entry : Packet α} :
    Origin p entry ↔ validPacket p entry := by
  constructor
  · rintro ⟨w,proof⟩
    exact ThorShipReads.replay proof (consistent (ThorShipReads.exactReads proof))
  · exact fun yes => ⟨recorded entry.2.2,yes⟩

def Local (p : ThorShipStore.Program α) (decoder : Decode α) :=
  ∀ raw packet, decoder raw = some packet → validPacket p packet

theorem editsOK {p : ThorShipStore.Program α} {dec} (ok : Local p dec) (d : Disk) (edits : List Edit) :
    admissibleWrites p dec d edits := by
  induction edits generalizing d with
  | nil => trivial
  | cons edit edits ih =>
    refine ⟨?_,ih _⟩
    cases edit <;> try trivial
    exact fun raw packet _ hit => recover.mpr (ok _ _ hit)

theorem anyDisk {p : ThorShipStore.Program α} {dec} (ok : Local p dec) (d : Disk) :
    sound p dec d :=
  fun _ _ _ _ hit => recover.mpr (ok _ _ hit)

theorem adaptive {p : ThorShipStore.Program α} {dec} (ok : Local p dec) (a : Attempt) (i d)
    (requests : Script α) : originTrace p dec a i d requests := by
  induction requests generalizing i d with
  | endRun => trivial
  | demand writes slot key w rest ih => exact ⟨editsOK ok d _,ih _ _ _⟩

-- Even a completely unused published slot is covered. The three edits
-- are a legitimate finite history and are sufficient to test any bytes.
def packetHistory (raw : Bytes) : List Edit :=
  [.beginWrite "unit" 0,.chunk 0 raw,.commit "unit" 0]

theorem arbitraryPacket {p : ThorShipStore.Program α} {dec} (ok : ∀ raw,
    admissibleWrites p dec empty (packetHistory raw)) : Local p dec := by
  intro raw packet hit
  exact recover.mp ((ok raw).2.2.1 raw packet (by simp [change,stage]) hit)

theorem allHistories {p : ThorShipStore.Program α} {dec} :
    Local p dec ↔ ∀ d es, admissibleWrites p dec d es :=
  ⟨editsOK,fun every => arbitraryPacket fun _ => every _ _⟩

def Required (p : Parts) :=
  ∀ a x, demanded (implementation p).allowed (implementation p).source a x →
      p.cache.provenance a x

-- The existing positive witness establishes a real, demanded invocation.
-- Admission and the source judgment ignore the prior cache contents.
theorem necessary {p : Parts} (positive : Witness.RequiredInputs p)
    (proof : Required p) : Local p.codec.program p.codec.decoder := by
  obtain ⟨a,x,_,admitted,valid,_⟩ := Witness.accepts positive
  apply arbitraryPacket
  intro raw
  have need : demanded (implementation p).allowed (implementation p).source
      {a with past := packetHistory raw} x := ⟨admitted,Or.inl valid⟩
  exact (proof _ _ need).1

theorem sufficient {p : Parts} (proof : Local p.codec.program p.codec.decoder) : Required p :=
  fun a _ _ => ⟨editsOK proof _ _,adaptive proof a _ _ _⟩

theorem exactOrigins {p : Parts} (positive : Witness.RequiredInputs p) :
    Required p ↔ Local p.codec.program p.codec.decoder :=
  ⟨necessary positive,sufficient⟩

end Production.Extraction.Replay
