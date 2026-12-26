import ThorJoinShared
import ThorSharedOutput

/- Execute the regular signature lookup, mandatory checks and ordered
   dispatcher over the recovered file. Produce source edits *before*
   comparing with the target grammar. No scalar source recognizer here. -/
namespace ThorSharedRender
open ThorSemanticSites
open ThorSemanticArithmetic (Plan plan)
open ThorInput (Edit applyEdits word)
open ThorRenderSteps (Render Handler nested)
open ThorRenderBoundary (Index tags)
open ThorScalar (Bytes ascii)
open ThorSharedOutput (pre)
set_option maxRecDepth 8192

def result : Option (List Edit) → Except Unit (List Edit)
  | some es => .ok es
  | none => .error ()

def decode (bs : List Nat) := bs.map Nat.toUInt8

abbrev Visit (f : File) := Render (Index f) Unit (List Edit) Unit

def visit {f : File} (child : Visit f) (id : Nat) : Option (List Edit) := do
  if h : id < f.w.length then (child ⟨id,h⟩ ()).2.toOption else none

-- Scalar blocks have no prologue other than the parameter and result
-- guards. Multiplication of two integers declines the string repeat rule.
def control (last block : Bool) (pos : Nat)
    (children : Unit → Option (List (List Edit))) : Handler Unit (List Edit) Unit := fun label _ =>
  if label == "return_values" && last then
    ((),some (.ok [⟨pos,pos,word "return "⟩]))
  else if label == "block" && block then
    ((),some (result ((children ()).map List.flatten)))
  else ((),none)

def probe (f : File) (p : Plan) (child : Visit f) (i : Index f) :
    Handler Unit (List Edit) Unit :=
  control (i.val == p.last) (i.val == p.body) (site f i).first
    (fun _ => (children f i).mapM (visit child))

def mark (pos : Nat) (rest : Option (List Edit)) : Option (List Edit) := do
  return Edit.mk pos (pos+1) [61] :: (← rest)

def fallback (f : File) (child : Visit f) : Visit f := fun i _ =>
  if kind f i == "Declaration" then
    let edits := do
      let [x] := ThorFrontResolve.ids f.l i | none
      let [v] ← group f i "values" | none
      let pos := (site f x).last + 2
      guard (f.bytes[pos]? == some 62)
      mark pos (visit child v)
    ((),result edits)
  else if kind f i == "Binary" then ((),.ok [])
  else ((),.error ())

def edits (native thor : Bool) (f : File) (p : Plan) :=
  visit (nested native (tags f thor) (fun _ _ => false) (probe f p)
    (fallback f) (fun _ _ => ((),.error ())) 3) p.body

theorem ordered (thor f p) : edits true thor f p = edits false thor f p := by
  simp only [edits,ThorRenderSteps.composition]

structure Parts where
  head : Bytes
  body : Bytes
  param : Bytes
  qual : Bool
  owner : Nat
  arg : Nat
  result : Nat
  deriving Repr, DecidableEq

-- Both readers produce spans, never new header or body bytes.
structure View where
  bytes : List Nat
  start : Nat
  pivot : Nat
  edits : List Edit
  param : Bytes
  qual : Bool
  owner : Nat
  arg : Nat
  result : Nat

def assemble (v : View) : Option Parts := do
  let head ← applyEdits (v.bytes.take v.pivot) 0 [⟨v.start,v.start+2,word "proc"⟩]
  let body ← applyEdits (v.bytes.drop v.pivot) v.pivot v.edits
  return ⟨decode head,decode body,v.param,v.qual,v.owner,v.arg,v.result⟩

def render (native : Bool) (sig : ThorSemanticBoundary.Signatures) (f : File)
    (thor : Bool) : Option View := do
  guard thor
  let entry :: _ := children f 0 | none
  let [fnId] ← group f entry "values" | none
  let p ← plan f fnId
  let start := (site f fnId).first
  let [(_,size)] ← sig.lookup ⟨(0,start),[]⟩ | none
  guard (size.bytes == 8 && size.alignment == 8 && size.cells == 1)
  let pivot := (site f p.body).first+2
  guard (f.bytes[pivot-1]? == some 10)
  let qual := f.w.any fun row => row.kind == "Ident" && row.name == "type_of"
  return ⟨f.bytes,start,pivot,← edits native thor f p,
    decode (bytesAt f p.param),qual,fnId,p.input,p.result⟩

def params : ThorShipStore.Key → ThorJoinShared.Params := fun _ => ("input",[],80,32,12,0)
def packet (native : Bool) (k : ThorShipStore.Key) (img : ThorFrontDiscovery.Image) :=
  ThorJoinShared.withFile native params k img none (render native)

def prepare (native : Bool) (k : ThorShipStore.Key) (img : ThorFrontDiscovery.Image) :=
  (packet native k img).bind assemble

theorem independent (k img) : prepare true k img = prepare false k img := by
  have same : render true = render false := by funext s f thor; simp only [render,ordered]
  simp only [prepare,packet,ThorJoinShared.withFile,ThorSemanticBoundary.equal,same]

-- Construct each site from the procedure and annotation nodes. The
-- independent reader expects particular numbers for each source shape.
def validation (salt : Bytes) (q : Parts) : Bytes :=
  let p := pre salt
  let validator := p ++ ascii "pure_validate_4f53cda18c2baa0c("
  let check := fun ty role id => validator ++ ty ++ ascii "," ++ ascii role ++
    ascii ",true,false,0,\" [" ++ p ++ ascii "pure_type_site_" ++ ascii (toString q.owner) ++
    [95] ++ ascii (toString (id : Nat)) ++ ascii "]\")\n\n"
  let query := (if q.qual then p ++ ascii "builtin." else []) ++ ascii "type_of(" ++ q.param ++ [41]
  check query "false" q.arg ++ check (ascii "int") "true" q.result

def write (salt : Bytes) (q : Parts) :=
  q.head ++ validation salt q ++ q.body ++ ThorSharedOutput.trailer salt

def expected (lib : Bool) (f : ThorScalar.File) : Parts :=
  ⟨ThorSharedOutput.header lib f,ThorScalar.rows .odin lib f.param f.steps,
    f.param,ThorSharedOutput.shadowed f,if lib then 5 else 3,
    if lib then 10 else 8,if lib then 13 else 11⟩

theorem printed (salt lib f) :
    write salt (expected lib f) = ThorSharedOutput.full salt lib f := by
  have num (n : Nat) (s : String) (h : toString n = s) : ascii (toString n) = ascii s := by rw [h]
  have a := num 3 "3" (by decide +kernel)
  have b := num 8 "8" (by decide +kernel)
  have c := num 11 "11" (by decide +kernel)
  have d := num 5 "5" (by decide +kernel)
  have e := num 10 "10" (by decide +kernel)
  have g := num 13 "13" (by decide +kernel)
  cases lib <;> simp only [write,validation,expected,ThorSharedOutput.full,ThorSharedOutput.guards,
    ↓reduceIte,Bool.false_eq_true,a,b,c,d,e,g,List.append_assoc] <;> rfl
end ThorSharedRender
