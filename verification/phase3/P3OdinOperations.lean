import P3Deployment

/- The external Odin frontend is consulted on Odin files only. A single
   typed result fixes the program, the entry points, and the input to the
   linker. The physical implementation and Thor's own driver are absent. -/
namespace Production.Standard.Final.Boundary.OdinOps
open Production.Standard.Final.Boundary.Contracts (OdinRequest Service)
open PartC (Tree)
open Provision (Kit)
open ThorInput (Bytes)
open ThorShipCall (Call)
set_option autoImplicit false

structure Job where
  kit : Kit
  executable : Bytes
  cwd : String
  command : Call
  roots : Tree

-- Two disks with the same entry files can have different dependency
-- diagnostics and work requirements, even when both fail checking.
structure Response where
  availability : External.Limits → Service
  reports : External.Limits → Delivery.Child.Capture → Prop

-- No driver verdict or expected Thor behavior is a parameter. Reading a
-- package can make more queries. Failure to obtain a read is not rejection.
structure Language where
  native : Inherited
  Object : Type
  check : Job → Operations → ThorShipReads.Task (Option Object)
  code : Object → Program
  produce : Job → Object → ThorShipReads.Task Boundary.Contracts.Output
  response : Job → Boundary.Contracts.Decision → ThorShipReads.Task Response

def selected (j : Job) : Bool :=
  (External.bytesAt j.kit.tools j.command.1 == some j.executable) &&
    !j.executable.isEmpty && (Launch.entry j.command).isSome

def permits (verb : Option String) (output : Boundary.Contracts.Output) : Bool :=
  match verb, output with
  | some "check", .checkOnly => true
  | some "doc", .checkOnly => true
  | some "doc", .otherFile path => !path.isEmpty
  | some "build", .linkError => true
  | some "build", .executable path | some "build", .otherFile path => !path.isEmpty
  | _, _ => false

def decideJob {α : Type} (j : Job) (checked : ThorShipReads.Task (Option α))
    (code : α → Program) (produce : α → ThorShipReads.Task Boundary.Contracts.Output) :
    ThorShipReads.Task Boundary.Contracts.Decision :=
  if !selected j then .fail else
    ThorShipReads.bind checked fun
      | none => .done .rejected
      | some obj =>
        let program := code obj
        if j.command.2.1.head? == some "check" then .done (.accepted program .checkOnly)
        else ThorShipReads.bind (produce obj) fun product =>
          if permits j.command.2.1.head? product then .done (.accepted program product) else .fail

def read (lang : Language) (k : Kit) (exe : Bytes) (ops : Operations)
    (cwd : String) (cmd : Call) (roots : Tree) : ThorShipReads.Task OdinRequest :=
  let j := Job.mk k exe cwd cmd roots
  ThorShipReads.bind (decideJob j (lang.check j ops) lang.code (lang.produce j)) fun d =>
    ThorShipReads.bind (lang.response j d) fun r =>
      .done ⟨d,r.availability,r.reports⟩

end Production.Standard.Final.Boundary.OdinOps
