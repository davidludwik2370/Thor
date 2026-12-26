import OdinObservations
import ProofHandoff

namespace Production.Standard.Final.Binding.OdinReview
open Boundary Boundary.Contracts Boundary.OdinOps
open ThorShipReads (run chain)
set_option autoImplicit false

-- A separation test on the actual input type of the production theorem.
-- Keep the checked code and all physical observations intact. Reclassify
-- a selected build product as a file, even when it is executable.
def rename (j : Job) (choose : Job → Bool) : Contracts.Output → Contracts.Output
  | .executable path =>
    if choose j && j.command.2.1.head? == some "build" then .otherFile path else .executable path
  | o => o

theorem allowed (j : Job) (choose : Job → Bool) (o) :
    permits j.command.2.1.head? (rename j choose o) = permits j.command.2.1.head? o := by
  cases o <;> try rfl
  simp only [rename]
  split
  · rename_i h
    rw [beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2]
    rfl
  · rfl

def revise (j : Job) (choose : Job → Bool) : Contracts.Decision → Contracts.Decision
  | .rejected => .rejected
  | .accepted c o => .accepted c (rename j choose o)

def reviseRequest (j : Job) (choose : Job → Bool) (req : OdinRequest) : OdinRequest :=
  { req with decision := revise j choose req.decision }

noncomputable def decision (o : Odin.Primitives) (j : Job) :=
  decideJob j (Odin.check o j (Odin.inherited o.platform j.kit j.executable))
    (Odin.program o) (Odin.produce o j)

-- Replay the original reader against the same disk for reports. This
-- avoids assuming that diagnostics are insensitive to the product kind.
noncomputable def change (o : Odin.Primitives) (choose : Job → Bool) : Odin.Primitives :=
  { o with
    link := fun j u => ThorShipReads.bind (o.link j u) fun out => .done (rename j choose out)
    report := fun j _ => ThorShipReads.bind (decision o j) (Odin.respond o j) }

theorem decisionRead (o : Odin.Primitives) (j : Job) (disk : ThorShipReads.World) :
    run disk (decision o j) =
      if !OdinOps.selected j then none else
        (run disk (o.elaborate j (Odin.inherited o.platform j.kit j.executable))).bind fun
          | none => some .rejected
          | some u =>
            let code := Odin.program o ⟨j,u⟩
            if j.command.2.1.head? == some "check" then some (.accepted code .checkOnly)
            else (run disk (o.link j u)).bind fun out =>
              if permits j.command.2.1.head? out then some (.accepted code out) else none := by
  unfold decision decideJob
  split
  · rfl
  simp only [Odin.check,chain]
  cases run disk (o.elaborate j (Odin.inherited o.platform j.kit j.executable)) with
  | none => rfl
  | some unit =>
    cases unit with
    | none => rfl
    | some u =>
      simp only [Option.bind_some,run,Option.map_some,Odin.produce,ite_true]
      split
      · rfl
      rw [chain]
      cases run disk (o.link j u) with
      | none => rfl
      | some out => simp only [Option.bind_some]; split <;> rfl

theorem decisionMap (o : Odin.Primitives) (choose : Job → Bool) (j disk) :
    run disk (decision (change o choose) j) =
      (run disk (decision o j)).map (revise j choose) := by
  rw [decisionRead,decisionRead]
  split
  · rfl
  simp only [change,chain]
  cases run disk (o.elaborate j (Odin.inherited o.platform j.kit j.executable)) with
  | none => rfl
  | some unit =>
    cases unit with
    | none => rfl
    | some u =>
      simp only [Option.bind_some]
      split
      · rfl
      cases run disk (o.link j u) with
      | none => rfl
      | some out =>
        simp only [Option.bind_some,run,allowed]
        split <;> rfl

noncomputable def request (o : Odin.Primitives) (j : Job) :=
  OdinOps.read (Odin.language o) j.kit j.executable
    (Odin.inherited o.platform j.kit j.executable) j.cwd j.command j.roots

theorem requests (o : Odin.Primitives) (j disk) :
    run disk (request o j) =
      (run disk (decision o j)).bind fun d =>
        (run disk (Odin.respond o j d)).map fun r => ⟨d,r.availability,r.reports⟩ := by
  unfold request OdinOps.read
  rw [chain]
  apply congrArg (Option.bind (run disk (decision o j)))
  funext d
  rw [chain]
  change ((run disk (Odin.respond o j d)).bind _) = _
  cases run disk (Odin.respond o j d) <;> rfl

theorem responseRead (o : Odin.Primitives) (choose : Job → Bool) (j disk d) :
    run disk (Odin.respond (change o choose) j d) =
      (run disk (decision o j)).bind fun original => run disk (Odin.respond o j original) := by
  cases d <;> exact chain disk _ _

theorem requestMap (o : Odin.Primitives) (choose : Job → Bool) (j disk) :
    run disk (request (change o choose) j) =
      (run disk (request o j)).map (reviseRequest j choose) := by
  rw [requests,requests,decisionMap]
  simp only [responseRead]
  cases run disk (decision o j) with
  | none => rfl
  | some d =>
    simp only [Option.bind_some,Option.map_some]
    cases run disk (Odin.respond o j d) <;> rfl

end Production.Standard.Final.Binding.OdinReview
