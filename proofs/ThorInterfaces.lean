import ThorAccounting

/- An external dependency is an occurrence, not a set of package names.
   A trusted part carries its complete normalized token sequence. Plain
   imports also count, even when the contents of the import are rewritten.
   File and side boundaries are preserved by checking each ledger separately. -/
namespace ThorInterfaces
open ThorAccounting

def needed (p : Part) : Bool :=
  decide (p.kind = .trusted) || p.words.head? == some "import"

abbrev Use := String × List String

def entry (p : Part) : Use := (if p.kind = .trusted then p.role else "", p.words)

def uses (l : Ledger) := (l.filter needed).map entry

-- No relying on equality of digests, count, or a subset test. This also
-- accounts for two identical calls at different positions in one file.
theorem recorded (l : Ledger) (xs : List Use) (ok : uses l = xs)
    (p : Part) (hp : p ∈ l) (h : needed p) : entry p ∈ xs := by
  rw [← ok]
  exact List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp,h⟩, rfl⟩

theorem cut (a b : Ledger) : uses (a ++ b) = uses a ++ uses b := by
  simp [uses]

end ThorInterfaces
