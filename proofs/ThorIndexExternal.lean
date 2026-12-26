import ThorIndexProduction

/- The direct-return fragment of the external parser. Independent of
   ThorInput.scan, derive, the flat node offsets and the expected result.
   Lex byte ranges, build a tree, then assign parent IDs during the walk. -/
namespace ThorIndexExternal
open ThorInput ThorIndexSource ThorIndexRoute ThorIndexFrontend
open ThorIndexBytes (Example raw)

structure Lexeme where
  spelling : String
  span : Span
  deriving Repr, DecidableEq

def consume (bs : Bytes) (offset : Nat) : Option (Lexeme × Bytes) := do
  let b::tail := bs | none
  let rest := if letter b then tail.takeWhile part else
              if digit b then tail.takeWhile digit else []
  let token := b::rest
  return (⟨textOf token,(offset,offset+token.length)⟩,tail.drop rest.length)

def tokenize : Nat → Bytes → Nat → Option (List Lexeme)
  | _,[],_ => some []
  | 0,_::_,_ => none
  | n+1,b::bs,i => do
    if [9,10,13,32].contains b then tokenize n bs (i+1)
    else
      let (t,tail) ← consume (b::bs) i
      return t::(← tokenize n tail t.span.2)

inductive Tree where
  | node (r : Row) (sub : List Tree)

def interval (first last : Lexeme) : Span := (first.span.1,last.span.2)

def branch (kind : String) (s : Span) (kids : List Tree)
    (rs : List (String × Span) := []) (gs : List (String × List Span) := [])
    (name := "") (op := "") : Tree :=
  .node ⟨kind,s,none,name,op,0,⟨rs,gs⟩⟩ kids

def identNode (t : Lexeme) := branch "Ident" t.span [] [] [] t.spelling

-- Append in visitor order. The index on entry, not the stack depth,
-- becomes the parent of every direct child.
def walk : Nat → Tree → Option Nat → Wire → Option Wire
  | 0,_,_,_ => none
  | n+1,.node r kids,p,acc =>
    kids.foldlM (fun rows t => walk n t (some acc.length) rows)
      (acc ++ [{r with parent := p}])

abbrev Separators := List (Nat × Span)

structure Export where
  nodes : Wire
  separators : Separators
  deriving DecidableEq

def fnTree (id intro rb openB closeB : Lexeme) (params : Tree) (args : Span)
    (result : Option Lexeme) (stmts : List Tree) : Tree :=
  let endTy := result.getD rb
  let signature := interval intro endTy
  let body := interval openB closeB
  let procedure := interval intro closeB
  let (results,rs) := match result with
    | none => ([],[])
    | some t =>
        let field := branch "Field" t.span [identNode t] [("type",t.span)] [("names",[])]
        ([branch "Fields" t.span [field]],[("results",t.span)])
  let sig := branch "ProcedureType" signature (params::results) (("params",args)::rs)
  let block := branch "Block" body stmts
  let proc := branch "Procedure" procedure [sig,block] [("body",body),("type",signature)] [("where",[])]
  branch "Declaration" (interval id closeB) [identNode id,proc] []
    [("attributes",[]),("names",[id.span]),("values",[procedure])]

def spellings (ts : List Lexeme) := ts.map Lexeme.spelling
def named (t : Lexeme) := identifier (word t.spelling)

def nameList : List Lexeme → Option (List Lexeme × List Lexeme)
  | x::sep::rest => do
    guard (named x)
    if sep.spelling == ":" then return ([x],rest)
    guard (sep.spelling == ",")
    let (ns,remaining) ← nameList rest
    return (x::ns,remaining)
  | _ => none

def groups : Nat → List Lexeme → Option (List Tree × Lexeme × List Lexeme)
  | 0, _ => none
  | fuel+1, ts => do
    let x::_ := ts | none
    let (names,l::tail) ← nameList ts | none
    let (typeNode,t,more) ← if l.spelling == "[" then do
        let r::elem::after := tail | none
        guard (spellings [r,elem] == ["]","int"])
        some (branch "ArrayType" (interval l elem) [identNode elem] [("elem",elem.span)],elem,after)
      else do
        guard (l.spelling == "int")
        some (identNode l,l,tail)
    let fieldNode := branch "Field" (interval x t) (names.map identNode ++ [typeNode])
      [("type",interval l t)] [("names",names.map Lexeme.span)]
    let sep::rest := more | none
    if sep.spelling == ")" then return ([fieldNode],t,more)
    guard (sep.spelling == ",")
    let (others,last,remaining) ← groups fuel rest
    return (fieldNode::others,last,remaining)

def formals (ts : List Lexeme) : Option (Tree × Span × List Lexeme) := do
  let x::_ := ts | none
  let (fs,last,rest) ← groups ts.length ts
  let s := interval x last
  return (branch "Fields" s fs,s,rest)

def frontend (src : Bytes) : Option Export := do
  let kw::pkg::id::a::sep::proc::lp::params ← tokenize src.length src 0 | none
  guard (kw.span.1 == 0 && named id && spellings [kw,pkg,a,sep,proc,lp] ==
    ["package","main",":",":","proc","("] && a.span.2 == sep.span.1)
  let (fields,ps,rest) ← formals params
  let rp::dash::gt::result::ob::ret::x::br::i::tail := rest | none
  guard (spellings [rp,dash,gt,result,ob,ret,br] == [")","-",">","int","{","return","["]
    && dash.span.2 == gt.span.1 && named x)
  let (key,sp,ending) ← if i.spelling == "-" then do
      let d::more := tail | none
      guard ((word d.spelling).all digit && i.span.2 == d.span.1)
      let lit := branch "Literal" d.span [] [] [] "" "integer"
      let s := interval i d
      some (branch "Unary" s [lit] [("expr",d.span)] [] "" "-",s,more)
    else do
      guard (named i)
      some (identNode i,i.span,tail)
  let [rb,cb,main,colon,sep2,intro,_,r,b,endB] := ending | none
  guard (spellings ending == ["]","}","main",":",":","proc","(",")","{","}"]
         && colon.span.2 == sep2.span.1)
  let index := branch "Index" (interval x rb) [identNode x,key] [("expr",x.span),("index",sp)]
  let stmt := branch "Return" (interval ret rb) [index] [] [("values",[interval x rb])]
  let funA := fnTree id proc rp ob cb fields ps (some result) [stmt]
  let empty := (r.span.1,r.span.1)
  let funB := fnTree main intro r b endB (branch "Fields" empty []) empty none []
  let file := branch "File" (0,src.length) [funA,funB] [("package",pkg.span)] [] pkg.spelling
  let rows ← walk src.length file none []
  return ⟨rows,[(id.span.1,sep.span),(main.span.1,sep2.span)]⟩

-- Apply only the declaration override from the parser packet. The direct
-- grammar has no edits, automatic parameters or feature replacements.
def merge (out : Export) : Wire := out.nodes.map fun row =>
  if row.kind == "Declaration" then
    match out.separators.lookup row.span.1 with
    | some s => {row with wire := {row.wire with roles := [("separator",s)]}}
    | none => row
  else row

def projected (src : Bytes) := (frontend src).map merge

set_option maxRecDepth 48000 in
set_option maxHeartbeats 8000000 in
theorem agreement (e : Example) : projected (raw e) = some (ThorIndexRows.rows e) := by
  cases e <;> decide +kernel

theorem same_input (e : Example) : projected (raw e) = ThorIndexRows.buildRows (raw e) :=
  (agreement e).trans (ThorIndexRows.recognized e).symm

end ThorIndexExternal
