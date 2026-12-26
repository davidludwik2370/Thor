import ThorIndexSource

/- An inverse for the checked file grammar. The declaration is parsed in
   Odin mode. Recover the arguments at the call site in the output bytes,
   including the two equal-typed alternatives. Check the entire context,
   including the unevaluated type witness, before assigning it meaning. -/
namespace ThorIndexOdin
open ThorInput ThorIndexSource ThorIndexPlan ThorIndex
open ThorIndexBytes (Example raw term)

def formals (header : Bytes) : Option Bindings := do
  let ts ← scan header 0 [] []
  let t::_ := ts.drop 7 | none
  guard (t.text == [40])
  let (env,rest) ← params true ts.length (ts.drop 8) [] []
  let [brace] ← pop (word "int") (← op 45 62 rest) | none
  guard (brace.text == [123])
  return bindings env

-- A type witness is a syntax obligation, never an extra runtime lookup.
-- The grammar intentionally recognizes only the checked helper.
def statements (a : Arguments) :=
  let saveView := a.stem ++ "base := " ++ a.header ++ "\n"
  let saveIndex := a.stem ++ "bound_0 := " ++ a.subscript ++ "\n"
  let guardText := a.sequence ++ ".normalize(" ++ "len" ++ "(" ++ a.stem ++
    "base)," ++ a.stem ++ "bound_0," ++ a.location ++ ",checked=" ++ "true" ++ ")"
  saveView ++ saveIndex ++ "return (" ++ a.stem ++ "base)[" ++ guardText ++ "]"

theorem statement_text (src : Bytes) (s : Site) (pre path : String) :
    odin (argsOf src s pre path) = statements (argsOf src s pre path) := by
  simp only [odin,statements,argsOf,ite_true,String.append_assoc]

-- The start of this production is anchored to the copied opening brace.
def introBytes (src : Bytes) (s : Site) (pre path : String) :=
  word ("\n" ++ declaration s pre ++ statements (argsOf src s pre path) ++ "\n}\n") ++
    (src.drop s.opening).take (s.start - s.opening) ++
    word (stem s pre ++ toString s.stop ++ "(")

def joinCall (s : Site) (b i tail : Bytes) :=
  b ++ ([44,32] ++ (match s.index with
    | .negative _ => tail
    | .variable .. => i ++ ([44,32] ++ tail)))

def actualIndex : Bound → Bytes
  | .negative _ => []
  | .variable n _ => n

def ending (src : Bytes) (s : Site) (pre : String) (b : Bytes) :=
  word ("type_of(" ++ pre ++ "sequence.element(") ++ b ++
    [41,41,41] ++ src.drop s.stop ++
    word ("\nimport " ++ pre ++ "sequence \"__thor_runtime:sequence\"\n")

def syntaxOf (src : Bytes) (s : Site) (pre path : String) (b i : Bytes) :=
  src.take s.opening ++ (introBytes src s pre path ++
    joinCall s b i (ending src s pre b))

theorem spelling (src : Bytes) (s : Site) (salt path : String) :
    layout src s salt path =
      syntaxOf src s (prefixOf salt) path s.base (actualIndex s.index) := by
  rw [layout,statement_text]
  cases h : s.index <;>
    simp only [stitch,syntaxOf,introBytes,joinCall,ending,h,argument,actualIndex,
      List.append_assoc,List.nil_append]

def captures (s : Site) (call : Bytes) :=
  let b := call.take s.base.length
  let rest := (call.drop s.base.length).drop 2
  (b,rest.take (actualIndex s.index).length)

theorem fields (s : Site) (rest : Bytes) :
    captures s (joinCall s s.base (actualIndex s.index) rest) =
      (s.base,actualIndex s.index) := by
  unfold captures joinCall
  rw [List.take_left, List.drop_left]
  cases h : s.index <;> simp [actualIndex]

def resolveCall (env : Bindings) (s : Site) (b i : Bytes) : Option Term := do
  let (slot,.slice) ← env.lookup b | none
  let arg ← match s.index with
    | .negative ds => some (Term.neg (.literal ds))
    | .variable .. => do
      let (index,.int) ← env.lookup i | none
      some (.localRef index)
  return .subscript slot arg

-- A changed argument is interpreted using its own declaration. Even
-- changing the witness to agree with that argument cannot hide a swap.
def readFile (src : Bytes) (s : Site) (salt path : String) (out : Bytes) : Option Term := do
  let pre := prefixOf salt
  let off := (src.take s.opening).length
  let env ← formals (out.take off)
  let (b,i) := captures s ((out.drop off).drop (introBytes src s pre path).length)
  guard (out == syntaxOf src s pre path b i)
  resolveCall env s b i

def slots (src : Bytes) (s : Site) :=
  (formals (src.take s.opening)).bind (fun env => resolveCall env s s.base (actualIndex s.index))

theorem inverse (src : Bytes) (s : Site) (salt path : String) :
    readFile src s salt path (layout src s salt path) = slots src s := by
  rw [spelling]
  simp only [readFile, syntaxOf,List.take_left,List.drop_left,fields,beq_self_eq_true,
    guard,ite_true,slots,bind,Option.bind,pure]

def execute (f : ThorEvaluation.Calls) (t : Term) : Work Int :=
  match t with
  | .subscript slot i =>
    let header := lift (ThorHeap.view slot)
    target (.helper ⟨header⟩ header (translate (embed f i)) schedule)
  | _ => target (translate (embed f t))

theorem semantics (f : ThorEvaluation.Calls) (t : Term) :
    execute f t = lift (ThorEvaluation.evaluate .checked f t) := by
  rw [← embedding,← compose]
  cases t <;> rfl

set_option maxRecDepth 32000
set_option maxHeartbeats 6000000
theorem reread (e : Example) (salt path : String) :
    readFile (raw e) (expected e) salt path (layout (raw e) (expected e) salt path)
      = some (term e) := by
  rw [inverse]
  cases e <;> decide +kernel

end ThorIndexOdin
