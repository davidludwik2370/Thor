import ThorShipInput
import ThorIndexCache

namespace ThorShipRecords
open ThorInput (Bytes)
open ThorShipStore
open ThorShipReads (run capture)
open ThorShipInput (Request snapshot)

-- The checksum preimage uses two NUL separators. The native predicates
-- restrict namespace and key to nonempty ASCII words without NUL.
def fields (ns key payload : Bytes) := ns ++ 0 :: (key ++ 0 :: payload)

theorem delimiter {a b xs ys : Bytes} (left : 0 ∉ a) (right : 0 ∉ b)
    (eq : a ++ 0::xs = b ++ 0::ys) : a = b ∧ xs = ys := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons c cs ih =>
    cases b with
    | nil =>
      have h := (List.cons.inj eq).1
      exact False.elim (left (List.mem_cons.mpr (.inl h.symm)))
    | cons d ds =>
      simp only [List.cons_append,List.cons.injEq] at eq
      have h := ih (by simp_all) (b:=ds) (by simp_all) eq.2
      exact ⟨List.cons.injEq .. |>.mpr ⟨eq.1,h.1⟩,h.2⟩

theorem separated {a b c x y z} (aid : 0 ∉ a) (bid : 0 ∉ b) (xid : 0 ∉ x) (yid : 0 ∉ y)
    (eq : fields a b c = fields x y z) : a = x ∧ b = y ∧ c = z := by
  obtain ⟨first,tail⟩ := delimiter aid xid eq
  exact ⟨first,delimiter bid yid tail⟩

-- A valid syntax record is tied to both parser/build identity and source.
-- A raw packet must be reinterpreted by its original decoder.
theorem packet {a b : ThorIndexCache.Request} (digest) (sizes : ThorIndexCache.Fits a)
    (other : ThorIndexCache.Fits b) (payload) (decode : Bytes → Option α) (v)
    (ok : (ThorIndexCache.read digest a (ThorIndexCache.encode digest b payload)).bind decode = some v) :
    a = b ∧ decode payload = some v := by
  obtain ⟨data,h,d⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨same,rfl⟩ := (ThorIndexCache.bound digest sizes other _ _).mp h
  exact ⟨same,d⟩

-- An optional root, an SDK listing and helper-only reads have the same
-- dependency semantics as ordinary files. The next read may depend on
-- an earlier value or on whether a path exists at all.
def source (requests : Key → Request) (dirs : Key → List (String × Bool)) :
    Program ThorFrontDiscovery.Image := fun k => snapshot (requests k) (dirs k)

theorem restored {requests dirs es i key w img}
    (hit : fetch (source requests dirs) es i key w = some img) :
    run w (snapshot (requests key) (dirs key)) = some img := by
  rw [fresh] at hit
  exact hit

theorem bindings {requests dirs es i key w img root flags loaded project}
    (ok : fetch (source requests dirs) es i key w = some img)
    (ready : ThorFrontHistory.load ⟨img,root,flags⟩ = some (loaded,project))
    (start actions cache)
    (ended : ThorFrontHistory.run start (ThorFrontCache.empty false) actions =
      (⟨img,root,flags⟩,cache)) (queries) :
    run w (snapshot (requests key) (dirs key)) = some img ∧
    (ThorFrontCache.batch (ThorFrontHistory.cold ⟨img,root,flags⟩) cache queries).1 =
      queries.map (ThorFrontHistory.respond loaded project) :=
  ⟨restored ok,ThorFrontHistory.independent ready start actions ended queries⟩

-- Compare the resolver's final binding to the entry-point search.
def resolve (k : String) (pairs : List (String × String)) :=
  pairs.foldl (fun acc p => if p.1 == k then some p.2 else acc) none

theorem collection (k : String) (pairs : List (String × String)) :
    resolve k pairs = pairs.reverse.lookup k := by
  suffices ∀ acc : Option String,
      pairs.foldl (fun acc p => if p.1 == k then some p.2 else acc) acc =
        (pairs.reverse.lookup k <|> acc) by
    simpa [resolve] using this none
  induction pairs with
  | nil => simp
  | cons a ps ih =>
    intro acc
    rw [List.foldl_cons,ih,List.reverse_cons]
    simp [List.lookup_append,List.lookup]
    by_cases eq : k = a.1
    · cases ps.reverse.lookup k <;> simp [eq]
    · cases ps.reverse.lookup k <;> simp [beq_eq_false_iff_ne.mpr eq,Ne.symm eq]

end ThorShipRecords
