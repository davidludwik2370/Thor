import InheritedOdin
import P3OdinOperations

namespace Production.Standard.Final.Binding.Odin
open Boundary Boundary.OdinOps
set_option autoImplicit false

-- The external reader receives Odin inputs and can request further
-- dependency bytes. Only typed Odin units reach the runtime or linker.
-- Check and build have the same static and dynamic language meanings.
structure Primitives where
  platform : PlatformOps
  Unit : Type
  elaborate : Job → Operations → ThorShipReads.Task (Option Unit)
  exports : Unit → PartC.Public
  procedures : Unit → Eval.Table
  start : Unit → PartC.Context → Option EntryPoint
  required : Unit → PartC.Context → PartC.Observation → Prop
  effects : Unit → List PartC.Effect → Prop
  link : Job → Unit → ThorShipReads.Task Contracts.Output
  report : Job → Option Contracts.Output → ThorShipReads.Task Response

structure Typed (p : Primitives) where
  job : Job
  unit : p.Unit

def check (p : Primitives) (j : Job) (ops : Operations) : ThorShipReads.Task (Option (Typed p)) :=
  ThorShipReads.bind (p.elaborate j ops) fun result =>
    .done (result.map fun u => ⟨j,u⟩)

def program (p : Primitives) (obj : Typed p) : Program :=
  ⟨p.exports obj.unit,p.procedures obj.unit,p.start obj.unit,
    p.required obj.unit,p.effects obj.unit⟩

noncomputable def produce (p : Primitives) (j : Job) (obj : Typed p) : ThorShipReads.Task Contracts.Output := by
  classical
  exact if j = obj.job then p.link j obj.unit else .fail

-- The diagnostics and resource interface cannot replace an accepted
-- program, change a decision, or inspect a behavior to choose a report.
def respond (p : Primitives) (j : Job) : Contracts.Decision → ThorShipReads.Task Response
  | .rejected => p.report j none
  | .accepted _ output => p.report j (some output)

noncomputable def language (p : Primitives) : Language where
  native := inherited p.platform
  Object := Typed p
  check := check p
  code := program p
  produce := produce p
  response := respond p

end Production.Standard.Final.Binding.Odin
