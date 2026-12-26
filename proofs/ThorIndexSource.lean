import ThorIndexBridge

/- The input to the shipping read kernel is derived from an entire source
   file. Use declaration identity even when both parameters have type []int.
   No names, locations or expression trees come from a certificate. -/
namespace ThorIndexSource
open ThorInput ThorIndexPlan ThorIndexBridge
open ThorIndexBytes (Example raw term)

abbrev Bindings := List (Bytes × (Nat × Ty))

def bindings (env : Env) : Bindings := env.map fun l => (l.name, l.id, l.ty)

theorem lookup (env : Env) (key : Bytes) :
    (bindings env).lookup key = (resolve key env).map (fun l => (l.id, l.ty)) := by
  induction env with
  | nil => rfl
  | cons l rest ih =>
    simp only [bindings, List.map_cons, List.lookup, resolve] at *
    by_cases h : key = l.name
    · simp [h]
    · simpa [show (key == l.name) = false by simpa using h, Ne.symm h] using ih

inductive Bound where
  | negative (digits : Bytes)
  | variable (name : Bytes) (slot : Nat)
  deriving DecidableEq, Repr

def operand : Bound → Term
  | .negative ds => .neg (.literal ds)
  | .variable _ x => .localRef x

structure Site where
  opening : Nat
  start : Nat
  stop : Nat
  pos : Nat
  owner : Bytes
  env : Bindings
  base : Bytes
  slot : Nat
  index : Bound
  deriving DecidableEq, Repr

def expression (s : Site) : Term := .subscript s.slot (operand s.index)

def siteOf (ts : Tokens) (p : Procedure) (ev : Event) : Option Site := do
  let .result (.subscript slot index) := ev.op | none
  let [use] ← accesses ev | none
  guard (!use.address && !use.byRef && !use.indexRef)
  let b::bracket::i::rest := ts.dropWhile (·.pos < use.pos) | none
  guard (use.pos == b.pos && bracket.text == [91])
  let (arg,close) ← match index, rest with
    | .neg (.literal ds),n::r::_ => do
      guard (i.text == [45] && n.text == ds)
      some (Bound.negative ds,r)
    | .localRef x,r::_ => some (Bound.variable i.text x,r)
    | _,_ => none
  guard (close.text == [93])
  return ⟨p.opening+1,b.pos,close.pos+1,i.pos,p.name,bindings ev.locals,b.text,slot,arg⟩

def formal (e : Event) : Bool := match e.op with
  | .param _ .slice | .param _ .int => true
  | _ => false

-- There is one ordinary returning procedure and a parameterless entry.
-- Exclude directives, markers and all other rewrites. Here both checks
-- are on and all caller captures are passed by value.
def project (src : Bytes) : Option Site := do
  let [p,q] ← derive false src | none
  guard (p.hasResult && q.name == word "main" && !q.hasResult && q.events.isEmpty)
  let ev ← p.events.getLast?
  guard (p.events.dropLast.all formal)
  let ts ← scan src 0 [] []
  guard (eraseMarkers ts |>.isEmpty)
  siteOf ts p ev

def parameters : Example → Bindings
  | .last => [(word "xs",0,.slice)]
  | _ => [(word "i",2,.int),(word "ys",1,.slice),(word "xs",0,.slice)]

def expected (e : Example) : Site :=
  match e with
  | .last => ⟨45,53,59,56,word "last",parameters e,word "xs",0,.negative [49]⟩
  | .left => ⟨57,65,70,68,word "pick",parameters e,word "xs",0,.variable [105] 2⟩
  | .right => ⟨57,65,70,68,word "pick",parameters e,word "ys",1,.variable [105] 2⟩

set_option maxRecDepth 32000
set_option maxHeartbeats 6000000

theorem projected (e : Example) : project (raw e) = some (expected e) := by
  cases e <;> decide +kernel

theorem resolved (e : Example) :
    ThorIndexBytes.returned (raw e) = some (expression (expected e)) := by
  rw [ThorIndexBytes.resolved]
  cases e <;> rfl

def textOf (b : Bytes) := String.ofList (b.map Char.ofNat)

def stem (s : Site) (pre : String) := pre ++ "access_" ++ toString s.start ++ "_"

def argsOf (src : Bytes) (s : Site) (pre path : String) : Arguments :=
  let before := src.take s.pos
  let line := 1 + before.count 10
  let col := 1 + (before.reverse.takeWhile (· != 10)).length
  let info := "{\"" ++ path ++ "\"," ++ toString line ++ "," ++ toString col ++
    ",\"" ++ textOf s.owner ++ "\"}"
  let arg := match s.index with
    | .negative ds => "-" ++ textOf ds
    | .variable .. => "(" ++ pre ++ "capture_1)"
  ⟨stem s pre,pre ++ "sequence","len",info,true,"(" ++ pre ++ "capture_0)",arg⟩

def declaration (s : Site) (pre : String) :=
  let second := match s.index with
    | .negative _ => ""
    | .variable .. => pre ++ "capture_1: $" ++ pre ++ "Capture_1, "
  stem s pre ++ toString s.stop ++ " :: proc \"odin\"(" ++
    pre ++ "capture_0: $" ++ pre ++ "Capture_0, " ++ second ++ "$" ++ pre ++
    "Result: typeid) -> " ++ pre ++ "Result {\n"

def argument (i : Bound) : Bytes :=
  match i with
  | .negative _ => []
  | .variable n _ => n ++ [44,32]

def prefixOf (salt : String) := "__thor_" ++ salt ++ "_"

-- Insert the helper at the opening brace, replace only the subscript.
-- The two original spans between these edits and after the expression
-- are copied verbatim, including comments and whitespace.
def stitch (src : Bytes) (s : Site) (pre body : String) : Bytes :=
  src.take s.opening ++ word ("\n" ++ declaration s pre ++ body ++ "\n}\n") ++
    (src.drop s.opening).take (s.start - s.opening) ++
    word (stem s pre ++ toString s.stop ++ "(") ++ s.base ++ [44,32] ++
    argument s.index ++ word ("type_of(" ++ pre ++ "sequence.element(") ++ s.base ++
    [41,41,41] ++ src.drop s.stop ++
    word ("\nimport " ++ pre ++ "sequence \"__thor_runtime:sequence\"\n")

def printFile (src : Bytes) (s : Site) (salt path : String) (steps : List Step) : Option Bytes :=
  let pre := prefixOf salt
  let a := argsOf src s pre path
  match run (supply a) kernel (steps.flatMap emit) [] with
  | (.ok bodyText,[.base,.bound]) => some (stitch src s pre bodyText)
  | _ => none

def lower (src : Bytes) (s : Site) (salt path : String) :=
  (ThorIndexDecode.decode production).bind (printFile src s salt path)

def compileFile (src : Bytes) (salt path : String) : Option Bytes :=
  (project src).bind (fun s => lower src s salt path)

def layout (src : Bytes) (s : Site) (salt path : String) :=
  stitch src s (prefixOf salt) (odin (argsOf src s (prefixOf salt) path))

theorem lower_total (src : Bytes) (s : Site) (salt path : String) :
    lower src s salt path = some (layout src s salt path) := by
  rw [lower,ThorIndexDecode.installed]
  simp only [Option.bind,printFile,ThorIndexBridge.body,layout]

theorem total (e : Example) (salt path : String) :
    compileFile (raw e) salt path = some (layout (raw e) (expected e) salt path) := by
  rw [compileFile,projected]
  exact lower_total ..

theorem splitWord (x y : String) : word (x ++ y) = word x ++ word y := by
  simp [word]

theorem parameters_from_input (e : Example) (pre path : String) :
    argsOf (raw e) (expected e) pre path = ThorIndexBytes.args e pre path := by
  cases e <;> simp only [expected, argsOf, stem, ThorIndexBytes.args, String.append_assoc]
  all_goals rfl

open ThorIndexBytes

theorem pieces (e : Example) :
    let s := expected e
    (raw e).take s.opening = word ("package main\n" ++ signature e) ∧
    ((raw e).drop s.opening).take (s.start - s.opening) = word " return " ∧
    (raw e).drop s.stop = word " }\nmain :: proc() {}\n" ∧
    s.base = word (actual e) ∧
    argument s.index = word (if e == .last then "" else "i, ") := by
  cases e <;> decide +kernel

def title (e : Example) (pre : String) := pre ++ (if e == .last then "access_53_59" else "access_65_70")
theorem headTitle (e : Example) (pre : String) :
    stem (expected e) pre ++ toString (expected e).stop = title e pre := by
  unfold title stem
  simp only [String.append_assoc]
  congr 1
  cases e <;> decide +kernel

theorem helperTitle (e : Example) (pre : String) :
    declaration (expected e) pre =
    title e pre ++ " :: proc \"odin\"(" ++
    pre ++ "capture_0: $" ++ pre ++ "Capture_0, " ++
    (if e == .last then "" else pre ++ "capture_1: $" ++ pre ++ "Capture_1, ") ++ "$" ++ pre ++
    "Result: typeid) -> " ++ pre ++ "Result {\n" := by
  unfold declaration
  rw [headTitle]
  cases e <;> rfl

theorem same_layout (e : Example) (pre msg : String) :
    stitch (raw e) (expected e) pre msg = word (surround e pre msg) := by
  obtain ⟨a,b,c,d,f⟩ := pieces e
  rw [stitch,a,b,c,d,f,helperTitle,headTitle]
  unfold surround
  rw [show [44,32] = word ", " by decide,
      show [41,41,41] = word ")))" by decide]
  simp only [← splitWord]
  rw [show "\n}\n return " = "\n}\n" ++ " return " by decide,
      show "))) }\nmain :: proc() {}\n\nimport " = ")))" ++ " }\nmain :: proc() {}\n" ++ "\nimport " by decide]
  simp only [String.append_assoc,title]

theorem same_image (e : Example) (salt path : String) :
    layout (raw e) (expected e) salt path = ThorIndexBytes.output e salt path := by
  rw [layout,parameters_from_input,ThorIndexBytes.printed,same_layout]
  rfl

-- Normal form of ThorInput.image after its edit list is applied. Empty
-- appends are the unselected by-reference, address, metadata and default
-- fragments. Keep the grouping so written reduces by computation even
-- though the path and generated names are symbolic.
def editsText (src : Bytes) (s : Site) (pre path : Bytes) :=
  let c0 := pre ++ word "capture_0"
  let c1 := pre ++ word "capture_1"
  let seq := pre ++ word "sequence"
  let ht := pre ++ word "access_" ++ decimal s.start ++ [95] ++ decimal s.stop
  let stem := pre ++ word "access_" ++ decimal s.start
  let b := stem ++ word "_base"
  let i := stem ++ word "_bound_0"
  let r := pre ++ word "Result"
  let formal := match s.index with
    | .variable .. => c1 ++ word ": $" ++ pre ++ word "Capture_1, "
    | _ => []
  let head := ht ++ word " :: proc \"odin\"(" ++ c0 ++ word ": $" ++ pre ++
    word "Capture_0, " ++ formal ++ [36] ++ r ++ word ": typeid) -> " ++ r ++ word " {\n"
  let info := sourceInfo src path s.owner s.pos
  let formula := match s.index with
    | .variable .. => [40] ++ c1 ++ [] ++ [41]
    | .negative ds => 45::ds
  let bodyText := b ++ word " := (" ++ c0 ++ word ")\n" ++ i ++ word " := " ++
      formula ++ word "\nreturn " ++ [] ++ [40] ++ b ++
      word ")[" ++ seq ++ word ".normalize(len(" ++ b ++ word ")," ++ i ++ [44] ++ info ++
      word ",checked=true)]" ++ [] ++ word "\n}\n"
  let call := ht ++ [40] ++ s.base ++ [44,32] ++ argument s.index ++ [] ++
      word "type_of(" ++ seq ++ word ".element(" ++ s.base ++ [41,41,41]
  let more := (src.drop s.opening).take (s.start-s.opening) ++ call ++
               (src.drop s.opening).drop (s.stop-s.opening)
  let out := src.take s.opening ++ ([10] ++ (head ++ bodyText) ++ []) ++ more
  out ++ [] ++ [] ++ (word "\nimport " ++ pre ++ word "sequence \"__thor_runtime:sequence\"\n")

-- The independent Stage 10 reader accepts only these bytes for interpolation.
def ImageInputs (salt path : Bytes) : Prop :=
  (salt.length == 12 && salt.all (fun c => digit c || (97 ≤ c && c ≤ 102))) = true ∧
  (!path.isEmpty && path.all (fun c => 32 ≤ c && c ≤ 126 && c != 34 && c != 92)) = true

theorem written (e : Example) (salt path : String) (ok : ImageInputs (word salt) (word path)) :
    imageAt e salt path =
      some (editsText (raw e) (expected e) (word (prefixOf salt)) (word path)) := by
  have pre : word (prefixOf salt) = word "__thor_" ++ word salt ++ [95] := by
    rw [prefixOf, splitWord, splitWord]
    rfl
  rw [pre]
  unfold imageAt image
  simp only [ok.1, ok.2]
  cases e <;> rfl

-- The layout identity itself does not depend on the three source spellings.
theorem edited (src : Bytes) (s : Site) (pre path : String)
    (offset : s.opening ≤ s.stop)
    (validName : word (textOf s.owner) = s.owner)
    (digits : ∀ ds, s.index = .negative ds → word (textOf ds) = ds) :
    editsText src s (word pre) (word path) =
      stitch src s pre (odin (argsOf src s pre path)) := by
  have drop : (src.drop s.opening).drop (s.stop - s.opening) = src.drop s.stop := by
    rw [List.drop_drop,Nat.add_sub_of_le offset]
  cases h : s.index <;> simp only [editsText,stitch,odin,argsOf,sourceInfo,decimal,
    declaration,stem,h,ite_true,drop,
    splitWord,validName,List.append_nil,List.append_assoc]
  · rw [digits _ h]
    rfl
  · rfl

theorem independent (e : Example) (salt path : String) (ok : ImageInputs (word salt) (word path)) :
    imageAt e salt path = some (layout (raw e) (expected e) salt path) := by
  rw [written e salt path ok]
  unfold layout
  congr 1
  apply edited
  · cases e <;> decide +kernel
  · cases e <;> decide +kernel
  · intro ds h
    cases e <;> simp only [expected, Bound.negative.injEq, reduceCtorEq] at h
    subst ds
    decide +kernel

end ThorIndexSource
