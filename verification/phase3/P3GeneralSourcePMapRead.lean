import P3GeneralSourcePMapShape
import P3GeneralSourcePrerequisites

namespace Production.Standard.General.Source.Raw.ParallelMap
open PartC (Callee Site)
open Sequence.Fold Control Resolved.Core Equations
open ThorFrontParse (Tree)
set_option autoImplicit false

def handler (c : Body.Context) (env : Lexical) (t : Tree) : Option (Work.Handler c) := do
  let key ← Work.callbackKey c env t
  let rows ← Body.assembleAt c.src c.answers c.cmd key
  return ⟨site c.unit t,key,rows⟩

variable {c : Body.Context}

theorem resolved {env t a} (ok : handler c env t = some a) :
    represents c.src c.answers (Body.bodies a.rows) a.key ∧
    a.project.table a.key = Linking.table (Equations.linked (Body.bodies a.rows)) a.key := by
  simp only [handler,Bind.bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,_,rows,rfl⟩ := ok
  exact ⟨Body.linkedAt rows List.mem_cons_self,rfl⟩

structure Request (c : Body.Context) where
  site : Site
  fn : Work.Handler c
  policy : Shape
  args : Control.Project Item
  written : List (Nat × Option (Body.Piece c))

-- Use the ordinary argument association. The dependent type argument
-- contributes a type in the call scope and no runtime evaluation.
def labels (t : Tree) : Option (List String) := do
  let xs ← group t "args"
  let names := xs.filterMap fun x =>
    if (header x).kind == "FieldValue" then (child x "field").map (fun e => (header e).name) else none
  return ["jobs","calculate"] ++ ["result_type","workers"].filter names.contains

def request (c : Body.Context) (env : Lexical) (t : Tree) : Option (Request c) := do
  let name ← Service.memberName c env t .parallel <|> Service.memberName c env t .basic
  guard (name == "pmap")
  let keys ← labels t
  let a ← Service.associate c.unit t keys
  let sorted ← Service.arrange a.positions a.args
  let xs::f::_ := sorted | none
  let data ← Body.expression c env xs
  let [.slice job] ← data.inferred | none
  let target ← handler c env f
  let [row] := Body.choices target.rows target.key | none
  let specified ← ((keys.zip sorted).lookup "result_type").mapM
    (Slot.localType c.src c.answers c.unit env.frames env.value env.atUse)
  let policy ← shape env.atUse job row.proc.head specified
  let mut actual := []
  for (arg,j) in a.args.zip a.positions do
    let p := site c.unit arg
    match ← keys[j]? with
    | "jobs" => actual := (0,some (← Body.place c p data [(.slice job,.value)]))::actual
    | "calculate" => actual := (1,none)::actual
    | "workers" =>
      let x ← Body.expression c env arg
      actual := (2,some (← Body.place c p x [(.native "int",.value)]))::actual
    | "result_type" => pure ()
    | _ => return ← none
  let xs := actual.reverse.filterMap Prod.snd
  guard (xs.all fun x => x.tests.all (·.value))
  let rows ← Initial.graph c.src c.answers c.cmd (xs.flatMap (·.targets))
  guard (Views.valid rows)
  return ⟨site c.unit t,target,policy,Body.executableBody rows c.head.key,actual.reverse⟩

def arguments (r : Request c) (env : Layout.Activation Item) : Work.Lane :=
  ⟨r.args,Control.ordered (r.written.map fun (_,expr) => match expr with
    | none => values [.callback (some r.fn.key)]
    | some x => Layout.instantiate x.code env),[]⟩

structure Batch where
  site : Site
  target : Work.Target
  policy : Shape
  jobs : Window
  count : Nat
  workers : Int

def deliver (r : Request c) (xs : List Item) : Option Batch := do
  let .data (.view w) :: .callback (some k) :: rest ←
    Service.arrange (r.written.map Prod.fst) xs | none
  guard (k == r.fn.key)
  let workers ← match rest with
    | [] => some 0
    | [n] => Work.number n
    | _ => none
  let stride := r.policy.job.layout.width
  guard (stride > 0 && w.size % stride == 0)
  return ⟨r.site,Work.target r.fn,r.policy,w,w.size / stride,workers⟩

end Production.Standard.General.Source.Raw.ParallelMap
