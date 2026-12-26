import ThorIndexFrontend

/- Build the pre-resolution node projection from Thor tokens. The pilot
   covers grouped []int and int parameters and a single return, followed by an empty main.
   Parent IDs are preorder indices. Spans and identifiers come from tokens,
   including for two distinct declarations of the same slice type. -/
namespace ThorIndexRows
open ThorInput ThorIndexSource ThorIndexFrontend ThorIndexRoute
open ThorIndexBytes (Example raw)

def rangeOf (a b : Token) : Span := (a.pos,b.pos+b.text.length)
def loc (a : Token) := rangeOf a a
def entry (kind : String) (pos : Span) (p : Nat)
    (roles : List (String × Span) := []) (groups : List (String × List Span) := [])
    (op : String := "") : Row :=
  ⟨kind,pos,some p,"",op,0,⟨roles,groups⟩⟩

def useOf (x : Token) (p : Nat) : Row :=
  ⟨"Ident",loc x,some p,textOf x.text,"",0,⟨[],[]⟩⟩

def declaration (id sep start stop : Token) :=
  entry "Declaration" (rangeOf id stop) 0 [("separator",loc sep)]
    [("attributes",[]),("names",[loc id]),("values",[rangeOf start stop])]

def procedure (p : Nat) (start endTy brace stop : Token) :=
  entry "Procedure" (rangeOf start stop) p
    [("body",rangeOf brace stop),("type",rangeOf start endTy)] [("where",[])]

def mainRows (k : Nat) : Tokens → Option Wire
  | [id,_,sep,start,_,r,brace,stop,_] =>
    let empty := (r.pos,r.pos)
    some [declaration id sep start stop, useOf id k, procedure k start r brace stop,
      entry "ProcedureType" (rangeOf start r) (k+2) [("params",empty)],
      entry "Fields" empty (k+3),entry "Block" (rangeOf brace stop) (k+2)]
  | _ => none

-- Flat pre-order indices come from the number of preceding name and type
-- rows. Consume the closing parenthesis here, before the result type.
def fields : Nat → Nat → Tokens → Option (Wire × Token × Tokens)
  | 0, _, _ => none
  | fuel+1, id, ts => do
    let group := ts.takeWhile (·.text != word ":")
    let first::_ := group | none
    let names := group.filter (·.text != word ",")
    let _::l::more := ts.drop group.length | none
    let (elem,rest,typeRows) ← if l.text == word "[" then do
        let r::ty::tail := more | none
        guard (r.text == word "]" && ty.text == word "int")
        some (ty,tail,[entry "ArrayType" (rangeOf l ty) id [("elem",loc ty)],
          useOf ty (id+1+names.length)])
      else do
        guard (l.text == word "int")
        some (l,more,[useOf l id])
    let fieldRows := entry "Field" (rangeOf first elem) 5 [("type",rangeOf l elem)]
      [("names",names.map loc)] :: ((names.map (fun n => useOf n id)) ++ typeRows)
    let sep::after := rest | none
    if sep.text == word ")" then return (fieldRows,elem,after)
    guard (sep.text == word ",")
    let (others,last,tail) ← fields fuel (id+fieldRows.length) after
    return (fieldRows ++ others,last,tail)

def params (x : Token) (ts : Tokens) : Option (Wire × Token × Tokens) := do
  let (args,last,rest) ← fields (ts.length+1) 6 (x::ts)
  return (entry "Fields" (rangeOf x last) 4 :: args,last,rest)

def buildRows (src : Bytes) : Option Wire := do
  -- The source recognizer checks punctuation, parameter and return types,
  -- declaration uses and end of file. This pass owns the concrete spans.
  let _ ← project src
  let _::pkg::_::id::_::sep::start::_::x::ts ← scan src 0 [] [] | none
  let (args,t,rest) ← params x ts
  let _::_::out::brace::ret::base::_::key::tail := rest | none
  let k := 5 + args.length
  let (bound,indices,ending) ← if key.text == word "-" then do
    let n::ns := tail | none
    let s := rangeOf key n
    some (s,[entry "Unary" s (k+5) [("expr",loc n)] [] "-",
             entry "Literal" (loc n) (k+7) [] [] "integer"],ns)
  else some (loc key,[useOf key (k+5)],tail)
  let close::stop::_::ms := ending | none
  let main ← mainRows (k+7+indices.length) ms
  let read := rangeOf base close
  let file : Row := ⟨"File",(0,src.length),none,textOf pkg.text,"",0,⟨[("package",loc pkg)],[]⟩⟩
  return [file,declaration id sep start stop,useOf id 1,procedure 1 start out brace stop,
    entry "ProcedureType" (rangeOf start out) 3 [("params",rangeOf x t),("results",loc out)]] ++
    args ++ [entry "Fields" (loc out) 4,entry "Field" (loc out) k [("type",loc out)] [("names",[])],
    useOf out (k+1),entry "Block" (rangeOf brace stop) 3,
    entry "Return" (rangeOf ret close) (k+3) [] [("values",[read])],
    entry "Index" read (k+4) [("expr",loc base),("index",bound)], useOf base (k+5)] ++ indices ++ main

def rows (e : Example) := (buildRows (raw e)).getD []

set_option maxRecDepth 32000
set_option maxHeartbeats 6000000

theorem recognized (e : Example) : buildRows (raw e) = some (rows e) := by
  cases e <;> decide +kernel

theorem produced (e : Example) : parse (raw e) (rows e) = some (packet e) := by
  cases e <;> decide +kernel

theorem source (e : Example) : parse (raw e) (rows e) = fromSource (raw e) := by
  rw [produced,projected_packet]

end ThorIndexRows
