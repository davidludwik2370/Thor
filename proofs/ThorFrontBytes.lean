import ThorInput

namespace ThorFrontBytes
open ThorInput

variable {raw cs w : Bytes} {ts : Tokens} {p : Nat}

theorem exactScan {out} (h : Cursor raw cs p w) (v : Valid raw ts)
    (result : scan cs p w ts = some out) : Valid raw out :=
  ThorFrontLex.exact (mode := .code) h v result

theorem source {tokens t} (ok : scan raw 0 [] [] = some tokens)
    (ht : t ∈ tokens) (real : t.text ≠ [59]) : Spelled raw t := by
  have init : Cursor raw raw 0 [] := ⟨[],rfl,rfl⟩
  have empty : Valid raw [] := by intro a ha; contradiction
  exact (exactScan init empty ok t ht).resolve_left real

end ThorFrontBytes
