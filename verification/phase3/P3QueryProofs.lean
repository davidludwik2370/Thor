import P3PackageLink

namespace Production.Standard.Packages.Query
open PartC
open ThorShipReads (World)
set_option autoImplicit false

-- The conflicting operand is a source diagnostic only after link and
-- the row grammar have both declined this very same package. Neither
-- compiler failure nor an unsuccessful read proves a contradiction.
def problemAt (w : World) (p : Platform) (i : Origins.Prepared) (n : Nat) : Option Cause := do
  guard (admits p i)
  let e ← i.entries.head?
  let c := context p i
  let q := Discovery.after w (requests c) i.root n
  let paths := ThorShipReads.run w (bindings q.visited)
  guard (q.pending.isEmpty && (linked c e.dir q paths).isNone &&
    (Contracts.Rows.Caller.derive c e.dir q).isNone)
  rejection c q paths

theorem selected {w p i n issue} (ok : problemAt w p i n = some issue)
    (more : Flow.Source) (es : List Effect) :
    Flow.resolve w es (extend more p i) = some (.invalid issue []) := by
  unfold problemAt at ok
  by_cases allowed : admits p i = true
  · cases first : i.entries.head? with
    | none => simp [guard,allowed,first] at ok
    | some e =>
      let c := context p i
      let q := Discovery.after w (requests c) i.root n
      let paths := ThorShipReads.run w (bindings q.visited)
      simp only [guard,allowed,↓reduceIte,first,pure,bind,Option.bind_some] at ok
      change (if q.pending.isEmpty && (linked c e.dir q paths).isNone &&
        (Contracts.Rows.Caller.derive c e.dir q).isNone then some () else none).bind
          (fun _ => rejection c q paths) = some issue at ok
      split at ok <;> try contradiction
      rename_i ready
      simp only [Bool.and_eq_true,List.isEmpty_iff,Option.isNone_iff_eq_none] at ready
      have fault : rejection c q paths = some issue := ok
      have fixed : Discovery.discover w (requests c) i.root = some q :=
        Discovery.atDepth (n := n) rfl (.inl ready.1.1)
      simp only [extend,first,allowed,↓reduceIte,Flow.resolve]
      rw [fixed]
      simp only [finish,ready.1.1,List.isEmpty_nil,↓reduceIte,observed]
      rw [ready.1.2]
      change Flow.resolve w es (Contracts.Rows.Caller.dispatch c e.dir q
        (fallback c q paths (more p i))) = _
      rw [Contracts.Rows.Caller.dispatch,ready.2,fallback,fault]
      rfl
  · simp [guard,allowed] at ok
    contradiction

-- For any types, reporting a conflict requires two statically different
-- primitive types. An unknown substitution is not itself a conflict.
theorem different {a b : Calls.Ty} (hit : incompatible a b) :
    a ≠ b ∧ a.concrete ∧ b.concrete := by
  simp [incompatible] at hit
  rcases hit with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

theorem argument {c vars parts span} (hit : firstConflict c vars parts = some span) :
    ∃ pair ∈ parts, Calls.region pair.2 = some span := by
  induction parts generalizing vars with
  | nil => contradiction
  | cons pair tail ih =>
    obtain ⟨t,xs⟩ := pair
    rw [firstConflict] at hit
    simp only [bind,Option.bind_eq_some_iff] at hit
    obtain ⟨e,_,got,_,rest⟩ := hit
    have later (more) (ok : firstConflict c more tail = some span) :
        ∃ pair ∈ (t,xs)::tail, Calls.region pair.2 = some span := by
      obtain ⟨p,mem,loc⟩ := ih ok
      exact ⟨p,List.mem_cons_of_mem _ mem,loc⟩
    split at rest
    · split at rest
      · exact ⟨_,List.mem_cons_self,by simpa using rest⟩
      · obtain ⟨more,_,ok⟩ := Option.bind_eq_some_iff.mp rest
        exact later more ok
    · obtain ⟨more,_,ok⟩ := Option.bind_eq_some_iff.mp rest
      exact later more ok

end Production.Standard.Packages.Query
