import ThorFrames

/- Closed, scalar, package-main call grammar. Offsets are byte offsets in the
   original input, even for implicit parameters and lifted declarations. -/
namespace ThorCallParse
open ThorInput (word Bytes scan identifier op pop Tokens Token Edit decimal)
open ThorCalls

def tok (s : String) := pop (word s)
def has (ts : Tokens) (s : String) := ts.head?.any (·.text == word s)

def nameOK (s : Bytes) :=
  identifier s && !["main","i32","T","R","ti"].any (word · == s) &&
    !(word "__thor_").isPrefixOf s

def kind (s : Bytes) : Option Kind :=
  if s == word "int" then some .wide else if s == word "i32" then some .narrow else none

def spelling : Kind → Bytes
  | .wide => word "int"
  | .narrow => word "i32"

def reference (generic dep : Bool) (s : Bytes) : Option Ref := do
  if generic && s == word "T" then return .param
  if dep && s == word "R" then return .dependent
  return .fixed (← kind s)

def secondArg (r : Tokens) : Option (Arg × Tokens) := do
  if !has r "," then return (.omitted,r)
  let _::a::ts := r | none
  if has ts "=" then
    let _::v::rest := ts | none
    return (.given a.text v.text,rest)
  if has ts "," then
    let b::rest ← tok "=" (← tok "R" ts.tail) | none
    return (.overrideType a.text (← kind b.text),rest)
  return (.given [] a.text,ts)

structure Parsed where
  node : Expr
  lo : Nat
  hi : Nat
  rest : Tokens

-- At most one unparenthesized binary operator at each level. In particular
-- the right subtree of a left-associative chain cannot silently regroup.
def expression : Nat → Bool → Tokens → Option Parsed
  | 0,_,_ | _,_,[] => none
  | fuel+1,allow,t::ts => do
    let a ← (do
      if t.text == [40] then
        let e ← expression fuel true ts
        let close::rest := e.rest | none
        guard (close.text == [41])
        return Parsed.mk e.node t.pos (close.pos+1) rest
      if has ts "(" then
        let x ← expression fuel true ts.tail
        let (a,r) ← secondArg x.rest
        let endTok::rest := r | none
        guard (endTok.text == [41])
        if let some ty := kind t.text then
          guard (a == .omitted)
          return ⟨.convert ty x.node,t.pos,endTok.pos+1,rest⟩
        guard (nameOK t.text)
        let span := Span.mk t.pos x.lo x.hi endTok.pos
        return ⟨.invoke span t.text x.node a,t.pos,endTok.pos+1,rest⟩
      let node ← (do
        if nameOK t.text then return Expr.localVar t.text
        guard (t.text.length == 1 && t.text.all ThorInput.digit)
        return .small (t.text.head! - 48))
      return ⟨node,t.pos,t.pos+t.text.length,ts⟩)
    if allow && (has a.rest "+" || has a.rest "-") then
      let b ← expression fuel false a.rest.tail
      return ⟨.binary (has a.rest "-") a.node b.node,a.lo,b.hi,b.rest⟩
    return a

def values (ts : Tokens) : Option (Expr × Tokens) := do
  let a ← expression ts.length true ts
  if has a.rest "," then
    let b ← expression a.rest.length true a.rest.tail
    return (.pack a.node b.node,b.rest)
  return (a.node,a.rest)

def semi (ts : Tokens) := if has ts ";" then ts.tail else ts

def body (ts : Tokens) (fn : Bool) : Option (Expr × Option Nat × Tokens) := do
  if has ts "if" then
    let _::x::r := ts | none
    let r ← tok "{" (← tok "0" (← op 61 61 r))
    let (a,r) ← values (← tok "return" r)
    let r ← tok ";" (← tok "}" (semi r))
    let (b,r) ← values (← tok "return" r)
    return (.ifZero x.text a b,none,semi r)
  let tail := !has ts "return"
  guard (!tail || fn)
  let (a,r) ← values (if tail then ts else ts.tail)
  return (a,if tail then ts.head?.map Token.pos else none,semi r)

def field (generic dep : Bool) (ts : Tokens) : Option ((Bytes × Ref) × Tokens) := do
  let t::r := ts | none
  if has r ":" then
    let _::u::rest := r | none
    guard (nameOK t.text)
    return ((t.text,← reference generic dep u.text),rest)
  return (([],← reference generic dep t.text),r)

def results (gen dep : Bool) (ts : Tokens) : Option (List (Bytes × Ref) × Tokens) := do
  if has ts "(" then
    let (a,r) ← field gen dep ts.tail
    let (b,r) ← field gen dep (← tok "," r)
    guard (a.1.isEmpty == b.1.isEmpty)
    return ([a,b],← tok ")" r)
  let t::r := ts | none
  return ([([],← reference gen dep t.text)],r)

inductive Mode where
  | expression | whole | location
  deriving DecidableEq

structure Lift where
  decl : Decl
  start : Nat
  firstType : Nat
  headerEnd : Nat
  stop : Nat

structure Options where
  param : Extra := .single
  lift : Option Lift := none
  metadata : Option (Bytes × Mode) := none
  dep : Bool := false
  edits : List Edit := []

def inlineDefault (n colon : Token) (r : Tokens) : Option (Options × Tokens) := do
  let id::r ← op 58 61 (colon::r) | none
  guard (id.text == word "proc")
  let a::r ← tok "(" r | none
  guard (nameOK a.text)
  let ty::r ← tok ":" r | none
  guard (ty.text == word "T")
  let result::r ← op 45 62 (← tok ")" r) | none
  guard (result.text == word "T")
  let r ← tok "{" r
  let v::close::rest ← tok "return" r | none
  guard (v.text == a.text && close.text == [125])
  let lift : Decl := {
    id := id.pos, name := word "__thor_inline_" ++ decimal id.pos,
    param := a.text, input := .param, results := [([],.param)], body := .localVar a.text }
  return ({ param := .handler n.text false (some id.pos), lift := some ⟨lift,n.pos+n.text.length,ty.pos,result.pos+1,close.pos+1⟩ },rest)

def automatic (n colon : Token) (x : Bytes) (ts : Tokens) : Option (Options × Tokens) := do
  let directive::r ← tok "#" (← op 58 62 (colon::ts)) | none
  let edit := Edit.mk (colon.pos+1) (colon.pos+2) [61]
  if directive.text == word "caller_location" then
    return ({ metadata := some (n.text,.location), edits := [edit] },r)
  guard (directive.text == word "caller_expression")
  if has r "(" then
    let rest ← tok ")" (← pop x r.tail)
    return ({ metadata := some (n.text,.expression), edits := [edit] },rest)
  return ({ metadata := some (n.text,.whole), edits := [edit] },r)

def params (fn gen : Bool) (x : Bytes) (ts : Tokens) : Option (Options × Tokens) := do
  if !has ts "," then return ({},ts)
  let _::n::colon::r := ts | none
  guard (nameOK n.text && colon.text == [58])
  if has r "=" then
    guard (gen && !fn)
    inlineDefault n colon r
  else if has r ">" then
    guard (!fn)
    automatic n colon x r
  else if has r "proc" || has r "fn" then
    let checkedFn := has r "fn"
    guard (fn == checkedFn && !gen)
    let r' ← tok ")" (← tok "int" (← tok "(" r.tail))
    let ret::rest ← op 45 62 r' | none
    guard (ret.text == word "int")
    let pos := (← r.head?).pos
    let opt : Options := {
      param := .handler n.text checkedFn none,
      edits := if checkedFn then [⟨pos,pos+2,word "proc"⟩] else [] }
    if !has rest "," then return (opt,rest)
    guard (!fn)
    let ty::more ← tok ":" (← tok "R" (← tok "$" rest.tail)) | none
    guard (ty.text == word "typeid")
    let more ← tok "result_type_of" (← tok "." (← tok "ti" (← tok "=" more)))
    let close::rest ← tok ")" (← pop x (← tok "(" (← pop n.text (← tok "(" more)))) | none
    guard (close.text == [41])
    return ({ opt with dep := true, edits := [⟨ty.pos+6,close.pos+1,[]⟩] },rest)
  else
    let y::r := r | none
    return ({ param := .second n.text (← kind y.text) },r)

def constraints (ts : Tokens) : Option (Option (List Kind) × List Edit × Tokens) := do
  if !has ts "where" then return (none,[],ts)
  let t::r := ts.tail | none
  guard (t.text == word "T")
  let a::r ← tok "[" (← tok "in" r) | none
  let (ks,r) ← (do
    let ka ← kind a.text
    if !has r "," then return ([ka],r)
    let _::b::ts := r | none
    return ([ka,← kind b.text],ts))
  let z::rest := r | none
  guard (z.text == [93])
  let checks := ks.map fun k => word "((T) == (" ++ spelling k ++ word "))"
  let text := [40] ++ List.intercalate (word " || ") checks ++ [41]
  return (some ks,[⟨t.pos,z.pos+1,text⟩],rest)

structure Header where
  decl : Decl
  opts : Options
  kindPos : Nat
  brace : Nat
  close : Nat
  implicitAt : Option Nat
  edits : List Edit

-- A generic binary operation can introduce a record-layout helper and a
-- separate numeric dispatch. Require that production before comparing bytes.
def genericArithmetic : Expr → Bool
  | .binary .. => true
  | .invoke _ _ a _ | .convert _ a => genericArithmetic a
  | .pack a b | .ifZero _ a b => genericArithmetic a || genericArithmetic b
  | _ => false

def definition (n : Token) (ts : Tokens) : Option (Header × Tokens) := do
  let k::r := ts | none
  let fn := k.text == word "fn"
  guard (fn || k.text == word "proc")
  let x::r ← tok "(" r | none
  guard (nameOK x.text)
  let r ← tok ":" r
  let gen := has r "$"
  let t::r := if gen then r.tail else r | none
  guard (gen == (t.text == word "T"))
  let input ← reference gen false t.text
  let (o,r) ← params fn gen x.text r
  let (outputs,r) ← results gen o.dep (← op 45 62 (← tok ")" r))
  let (cs,edits,r) ← constraints r
  guard (gen || cs.isNone)
  let brace::r := r | none
  guard (brace.text == [123])
  let (e,tail,r) ← body r fn
  guard (!gen || !genericArithmetic e)
  let close::r := r | none
  guard (close.text == [125])
  let d : Decl := {
    id := n.pos, name := n.text, param := x.text, input := input,
    extra := o.param, metadata := o.metadata.map Prod.fst, typeDefault := o.dep,
    results := outputs, accepts := cs, pureFn := fn, body := e }
  let fixed := input == .fixed .wide
  if fn then
    guard (fixed && outputs == [([],.fixed .wide)] && cs.isNone)
  if o.dep || (match o.param with | .handler _ _ none => true | _ => false) then guard fixed
  return (⟨d,o,k.pos,brace.pos,close.pos,tail,o.edits ++ edits⟩,← tok ";" r)

structure Request where
  name : Bytes
  start : Nat
  stop : Nat
  callee : Bytes
  callStart : Nat
  callStop : Nat

structure File where
  headers : List Header := []
  groups : List (Bytes × List Bytes) := []
  requests : List Request := []
  intrinsics : Option Nat := none

def declarations : Nat → File → Tokens → Option File
  | 0,_,_ | _,_,[] => none
  | fuel+1,file,n::r => do
    let r ← op 58 58 r
    if n.text == word "main" then
      let r ← tok ")" (← tok "(" (← tok "proc" r))
      let rest ← tok "}" (← tok "{" r)
      guard ((semi rest).isEmpty && !file.headers.isEmpty)
      return file
    guard (nameOK n.text)
    if has r "ti" then
      let name::rest ← tok "(" (← tok "result_type_of" (← tok "." r.tail)) | none
      let v::rest ← tok "(" rest | none
      let close::z::rest := rest | none
      guard (close.text == [41] && z.text == [41] && v.text.length == 1 && v.text.all ThorInput.digit)
      let q := Request.mk n.text (← r.head?).pos (z.pos+1) name.text name.pos (close.pos+1)
      declarations fuel { file with requests := file.requests ++ [q] } (← tok ";" rest)
    else if has r "proc" && has r.tail "{" then
      let a::rest := r.tail.tail | none
      let b::rest ← tok "," rest | none
      let g := (n.text,[a.text,b.text])
      declarations fuel { file with groups := g :: file.groups } (← tok ";" (← tok "}" rest))
    else
      let (h,rest) ← definition n r
      declarations fuel { file with headers := file.headers ++ [h] } rest

def bindings (d : Decl) :=
  let second := match d.extra with
    | .single => []
    | .handler n .. | .second n _ => [n]
  [d.param] ++ second ++ d.metadata.toList ++ (d.results.map Prod.fst).filter (!·.isEmpty)

def distinct (names : List Bytes) := names.eraseDups.length == names.length

def read (src : Bytes) : Option (File × Program × Graph) := do
  guard (src.all fun c => c != 47 && c != 13 && c < 128)
  let ts ← scan src 0 [] []
  guard (!ts.any fun t => (word "__thor_").isPrefixOf t.text)
  let r ← tok ";" (← tok "main" (← tok "package" ts))
  let (pos,r) ← (do
    if !has r "import" then return (none,r)
    let path::rest ← tok "ti" r.tail | none
    guard (path.text == word "\"thor:intrinsics\"")
    return (some path.pos,← tok ";" rest))
  let f ← declarations r.length { intrinsics := pos } r
  let ds := f.headers.map Header.decl
  let names := ds.map Decl.name ++ f.groups.map Prod.fst ++ f.requests.map Request.name
  guard (distinct names && ds.all (fun d => distinct (bindings d ++ names)))
  guard (f.groups.all fun (_,ns) => distinct ns && ns.all fun n => ds.any (·.name == n))
  guard (pos.isSome == (!f.requests.isEmpty || ds.any Decl.typeDefault))
  let p := Program.mk (ds ++ f.headers.filterMap (fun h => h.opts.lift.map Lift.decl)) f.groups
  let g ← elaborate p
  guard (!(evidence g).isEmpty || !f.requests.isEmpty)
  return (f,p,g)

end ThorCallParse
