import P3TicketCases
import P3TicketHistory

namespace Production.Standard.Tickets.Boundary
open PartC (Ref)
open ThorFrontResolve (spelling)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

def file := "/p/main.thor"
def probe (body : String) (pkg := "thor:shared") :=
  Blocks.read file (spelling ("package main\nimport \"core:fmt\"\nimport s \"" ++
    pkg ++ "\"\nmain :: proc() {\nx := s.create(1)\n" ++ body ++ "\nfmt.println(1)\n}\n"))

-- Unsupported constructs remain for the general language. These must
-- never turn into an unrelated successful, integer-only computation.
theorem resolution :
    (probe "r := s.try_read(x)\nfmt.println(s.get(r))").isSome ∧
    (probe "r := s.try_read(x)" "other:shared").isNone ∧
    (probe "s := 9\ns.release(x)").isNone ∧
    (probe "s := s.try_read(x)").isNone ∧
    (probe "r := shared.try_read(x)").isNone ∧
    (probe "z := s.get(x)").isNone ∧
    (probe "r := s.try_read(x)\ns.set(r, 1)").isNone ∧
    (probe "w := s.try_write(x)\ns.set(w, true)").isNone ∧
    (probe "r := s.try_read(x)\nz := s.child(r)").isNone ∧
    (probe "w := s.downgrade(x)\nr := s.try_read(w)").isNone ∧
    (probe "r := s.try_read(x)\nr = s.try_write(x)").isNone ∧
    (probe "a :> x\na = x").isNone ∧
    (probe "if true {\nr := s.try_read(x)\n}\ns.release(r)").isNone ∧
    (probe "z := s.upgrade(x)").isNone := by decide +kernel

def ty : Shape := ⟨.int,0⟩
def w : Window := ⟨⟨1,2,0⟩,8,true,some 9⟩
def owner : Key := ⟨w.base,⟨1,.strong⟩⟩
def fresh := ({} : Pool).install 0 ty none w
def saturated := {fresh with counts := [(ty,2^64-1)]}

-- Exhaustion and ordinary failure are different outcomes.
theorem limits :
    (saturated.issue (some owner) .read).isNone ∧
    (saturated.issue none .read).isSome ∧
    ((saturated.issue (some ⟨w.base,⟨3,.strong⟩⟩) .read).bind Prod.snd).isNone ∧
    (saturated.issue (some ⟨w.base,⟨3,.strong⟩⟩) .read).isSome ∧
    (fresh.access 0 false).isNone ∧
    (fresh.close (some owner)).reclaim = some (w,none) ∧
    ((fresh.close (some owner)).next.close (some owner)).reclaim = none := by decide +kernel

def repeated :=
  (fresh.close (some owner)).next.install 0 ty none {w with base := ⟨1,3,0⟩}

theorem oldHandle :
    repeated.valid 0 ∧ (repeated.cell owner).isNone ∧
    (repeated.close (some owner)).next.valid 0 ∧
    (repeated.close (some owner)).reclaim = none := by decide +kernel

end Production.Standard.Tickets.Boundary
