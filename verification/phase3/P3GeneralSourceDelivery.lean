import P3GeneralSourceReadiness
import P3Work

/- Each demanded application uses its checked form under the previously
   issued receipts. The host and runtime table differ only in their
   entry and output conventions. No second body dictionary is supplied. -/
namespace Production.Standard.General.Source.Raw.Compile
open PartC (Site Callee Value Shared)
open Check Resolved.Core Equations Control
set_option autoImplicit false
variable {s : Universe} {cmd : Argv.Command}

def table (rs : Body.Rows s cmd) (saved : Saved) :=
  Linking.table (linked [rs.map fun r => r.attach (receipts saved r.key)])

theorem original (rs : Body.Rows s cmd) :
    table rs [] = Linking.table (linked (Body.bodies rs)) := rfl

theorem sameBody {a p r} (hit : Body.routine s a cmd p = some r) (saved) :
    (r.attach saved).head = r.proc.head ∧ (r.attach saved).form = r.proc.form := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,same⟩ := Body.origin hit
  exact same saved

def project (ms : Members s cmd) (main : Callee) (saved : Saved) : Project Item :=
  {Startup.program ms main with table := table (allRows ms) saved}

theorem ordinary (ms : Members s cmd) (main) :
    project ms main [] = Startup.program ms main := rfl

-- The result type already fixed at the application determines the
-- encoding, including for zero elements. Keep the existing int-array
-- representation and use the structural name for other fixed arrays.
def arrayTag : Ground → Option String
  | .fixed _ (.native "int") => some "int-array"
  | t@(.fixed ..) => Process.typeName t
  | _ => none

def typedBits : Slot.Shape → Item → Option ThorInput.Bytes
  | .leaf r,x => (Scalars.image r x).map PartC.Value.bits
  | .fixed n elem,.array xs => do
    guard (xs.length = n)
    return (← xs.mapM (typedBits elem)).flatten
  | _,_ => none

def serialize (output : Wiring.Pack) (xs : List Item) : List Value :=
  match output with
  | [(t@(.fixed ..),.value)] =>
    (do
      let [x@(.array _)] := xs | none
      let shape ← Slot.ofType t
      let bits ← typedBits shape x
      guard (bits.length = shape.size)
      return (⟨← arrayTag t,bits,[]⟩ : Value)).toList
  | _ => Early.encode xs

def helper (rs : Body.Rows s cmd) (saved : Saved) (j : Request) : Project Item where
  pointerBytes := 8
  positive := by decide
  table := table rs saved
  entry _ := none
  encode := serialize j.call.output

theorem shared (ms : Members s cmd) (main saved j) :
    (helper (allRows ms) saved j).table = (project ms main saved).table := rfl

def restoreArray (ty : Ground) (v : Value) : Option Item := do
  let shape ← Slot.ofType ty
  let tag ← arrayTag ty
  guard (v.ty = tag ∧ v.references = [] ∧ v.bits.length = shape.size)
  shape.decode v.bits

theorem arrayExtent {t v x} (made : restoreArray t v = some x) :
    ∃ shape, Slot.ofType t = some shape ∧ arrayTag t = some v.ty ∧
      v.references = [] ∧ v.bits.length = shape.size ∧ shape.decode v.bits = some x := by
  simp only [restoreArray,Bind.bind,Option.bind_eq_some_iff] at made
  obtain ⟨shape,h,tag,ty,_,info,decode⟩ := made
  simp [guard] at info
  exact ⟨shape,h,by rw [info.1,ty],info.2.1,info.2.2,decode⟩

def transport (j : Request) (v : Value) : Option Item := do
  let [(ty,.value)] := j.call.output | none
  match ty with
  | .fixed .. => restoreArray ty v
  | _ => Early.restore (← Body.scalarAbi ty) v

def reify (j : Request) (vs : List Value) (after : Shared) : Option Item := do
  guard (after = Literal.initial)
  let v ← vs.head?
  guard (vs = [v] ∧ v.references = [])
  let item ← transport j v
  guard (serialize j.call.output [item] = [v])
  return item

theorem localImage {j vs state x} (h : reify j vs state = some x) :
    state = Literal.initial ∧ ∃ v, vs = [v] ∧ v.references = [] ∧ serialize j.call.output [x] = [v] := by
  simp only [reify,Bind.bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
  obtain ⟨_,same,v,_,_,info,_,_,_,encoded,rfl⟩ := h
  simp [guard] at same info encoded
  exact ⟨same,v,info.1,info.2,encoded⟩

def application (rs : Body.Rows s cmd) (saved : Saved) (j : Request) :
    Option (Flow.Config (helper rs saved j).machine) := do
  guard (saved.lookup j.key).isNone
  let d ← j.call.direct
  let x := Operand.call d j.args
  let code ← Operand.complete (files := s.files.map Prod.fst) (cmd := cmd) [j.owner] x []
    (j.call.atCall,j.call.output)
  let run := Layout.instantiate code ⟨j.site,[],0,receipts saved j.owner⟩
  return Control.config (helper rs saved j) (Authority.enter Literal.initial []) run [] 0

theorem fromOperand {rs : Body.Rows s cmd} {saved j q} (made : application rs saved j = some q) :
    saved.lookup j.key = none ∧
    ∃ d, j.call.direct = some d ∧ ∃ code : Operand.Bound (s.files.map Prod.fst) cmd,
      Operand.complete [j.owner] (.call d j.args) [] (j.call.atCall,j.call.output) = some code ∧
      ∃ tree, let form := code.val.form []
              let rule := code.val.rule ⟨j.site,[],0,receipts saved j.owner⟩
              Specified (s.files.map Prod.fst) cmd rule (derive rule form) form tree ∧
              q = Control.config (helper rs saved j) (Authority.enter Literal.initial []) (evaluate tree) [] 0 := by
  simp only [application,Bind.bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at made
  obtain ⟨_,empty,d,e,code,ok,rfl⟩ := made
  obtain ⟨tree,typed,evaluated⟩ := Layout.atEnvironment code ⟨j.site,[],0,receipts saved j.owner⟩
  exact ⟨by simpa [guard] using empty,d,e,code,ok,tree,typed,by rw [evaluated]⟩

end Production.Standard.General.Source.Raw.Compile
