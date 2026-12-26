import ThorFrontGraph
import ThorFrontStructure
import ThorFrontCallable
import ThorFrontWhere

/- Collect signatures before checking bodies. File indices include inactive
   headers. Struct identity is the defining file and struct keyword offset.
   Aliases always resume lookup at their own declaration, even across imports. -/
namespace ThorFrontCatalog
open ThorFrontCallable
open ThorInput (Token Tokens identifier digit)
open ThorFrontRead (str tok nextTo commaList visibility condition)
open ThorFrontFiles ThorFrontDiscovery ThorFrontInfer ThorFrontDispatch ThorFrontArguments

abbrev Raw := Decl Tokens

def untilSemi : Nat → Tokens → Option (Tokens × Tokens)
  | 0,[] => some ([],[])
  | _+1,[] => none
  | depth,t::ts => do
    if depth == 0 && tok t ";" then return ([],ts)
    if depth == 0 && tok t "}" then return ([],t::ts)
    let n := if tok t "{" then depth+1 else if tok t "}" then depth-1 else depth
    let (xs,rest) ← untilSemi n ts
    return (t::xs,rest)

-- Export affects linkage, not lexical visibility. Keep inherited file
-- privacy and leave every other attribute to the existing reader.
def declVisibility (fileOnly : Bool) (ts : Tokens) :=
  match ts with
  | a::l::attr::r::tail =>
    if tok a "@" && tok l "(" && tok attr "export" && tok r ")" then
      some (fileOnly,tail.dropWhile (tok · ";"))
    else visibility fileOnly ts
  | _ => visibility fileOnly ts

def collectRaw (file : Nat) (h : Header) : Nat → Path → Tokens → Option (List Raw × Tokens)
  | 0,_,_ => none
  | _+1,path,[] => if path.isEmpty then some ([],[]) else none
  | n+1,path,t::ts => do
    if tok t ";" then return ← collectRaw file h n path ts
    if tok t "}" then
      guard (!path.isEmpty)
      return ([],ts)
    if tok t "when" then
      let (c,l::tail) ← condition ts | none
      guard (tok l "{")
      let (yes,next) ← collectRaw file h n ((c,true)::path) tail
      let (no,after) ← match next with
        | a::b::r => if tok a "else" && tok b "{" then
            collectRaw file h n ((c,false)::path) r else some ([],next)
        | _ => some ([],next)
      let (more,endTs) ← collectRaw file h n path after
      return (yes ++ no ++ more,endTs)
    let (priv,name::a::b::tail) ← declVisibility h.localOnly (t::ts) | none
    guard (identifier name.text && tok a ":" && tok b ":" && nextTo a b)
    let (body,next) ← untilSemi 0 tail
    guard (!body.isEmpty)
    let (more,after) ← collectRaw file h n path next
    return (⟨(file,name.pos),h.source.dir,str name,priv,path,body⟩::more,after)

def readFile (h : Header) (file : Nat) : Option (List Raw) := do
  if !h.active then return []
  -- This compiler intrinsic has no executable Thor implementation. Recognize
  -- only the current distribution file at the modeled collection location.
  if h.source.dir == "runtime/intrinsics" then
    guard (h.source.name == "intrinsics.thor" &&
      h.source.raw == ThorInput.word (include_str "../runtime/intrinsics/intrinsics.thor"))
    return []
  guard (decide ((h.imports.filter (·.alias != "_")).map Edge.alias).Nodup)
  let (ds,[]) ← collectRaw file h (h.body.length+1) [] h.body | none
  return ds

structure Catalog where
  hs : List Header
  flags : Flags
  ds : List Raw

def read (hs : List Header) (flags : Flags) : Option Catalog := do
  let groups ← hs.zipIdx.mapM fun (h,i) => readFile h i
  return ⟨hs,flags,groups.flatten⟩

theorem provenance {hs flags c} (ok : read hs flags = some c) {d} (found : d ∈ c.ds) :
    ∃ h i group, (h,i) ∈ hs.zipIdx ∧ h.active = true ∧ readFile h i = some group ∧ d ∈ group := by
  simp only [read,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨groups,parsed,eq⟩ := ok
  cases eq
  obtain ⟨group,member,inside⟩ := List.mem_flatten.mp found
  obtain ⟨⟨h,i⟩,mem,seen⟩ := (ThorFrontPackage.image parsed _).mp member
  refine ⟨h,i,group,mem,?_,seen,inside⟩
  cases e : h.active with
  | true => rfl
  | false =>
    change readFile h i = some group at seen
    simp [readFile,e] at seen
    cases seen
    contradiction

def imports (c : Catalog) (d : Raw) := (c.hs[d.site.1]?.map Header.imports).getD []

def directoryOf (c : Catalog) (d : Raw) (s : String) : Option String :=
  ((imports c d).find? (fun e => e.alias == s && e.alias != "_")).map Edge.dir

def request (c : Catalog) (d : Raw) (pkg : Option String) (name : String) : Request :=
  let localQ : Request := ⟨d.site.1,d.pkg,name,false⟩
  match pkg with
  | some p => ⟨d.site.1,p,name,true⟩
  | none =>
    if (lookup c.flags localQ c.ds).isSome then localQ else
    match (imports c d).find? fun e => (e.opened || e.picks.contains name) &&
        (lookup c.flags ⟨d.site.1,e.dir,name,true⟩ c.ds).isSome with
    | some e => ⟨d.site.1,e.dir,name,true⟩
    | none => localQ

def tag (i : Location) := "@" ++ toString i.1 ++ ":" ++ toString i.2

def tagOf (d : Raw) : Option String := do
  let k ← d.payload.head?
  guard (tok k "struct")
  return tag (d.site.1,k.pos)

def qualified (c : Catalog) (d : Raw) (t : Token) (ts : Tokens) :
    Option (Option String × Token × Tokens) := do
  guard (identifier t.text)
  if let dot::name::rest := ts then
    if tok dot "." then
      if let some dir := directoryOf c d (str t) then
        guard (identifier name.text)
        return (some dir,name,rest)
  return (none,t,ts)

def scalar (s : String) := numeric s || ["bool","b8","b16","b32","b64","string","cstring",
    "rune","rawptr","typeid"].contains s

-- Both "$A,$B:typeid" and "$A:typeid,$B:typeid" bind in declaration order.
def recordNames : Tokens → Option (List String × Tokens)
  | dollar::n::sep::ts => do
    guard (tok dollar "$" && nextTo dollar n && identifier n.text)
    if tok sep ":" then
      let t::tail := ts | none
      guard (tok t "typeid")
      return ([str n],tail)
    guard (tok sep ",")
    let (ns,r) ← recordNames ts
    return (str n :: ns,r)
  | _ => none

def recordHeader (d : Raw) : Option (List String × Tokens) := do
  let kw::l::tail := d.payload | none
  guard (tok kw "struct")
  if tok l "{" then return ([],tail)
  guard (tok l "(")
  let (groups,brace::r) ← commaList ")" recordNames tail.length tail | none
  let params := groups.flatten
  guard (tok brace "{" && !params.isEmpty && decide params.Nodup)
  return (params,r)

def instantiateRecord (site : String) (params : List String) (xs : List Actual) : Option Ty := do
  let ordered ← arrange (params.map (·,Ty.atom "typeid" false)) xs
  return .record site (← ThorFrontStructure.arguments params (ordered.map Actual.ty))

-- A permutation alone would permit exchanging two named arguments.
-- Certify the label at each occupied declaration slot as well.
def alignedArgs (params : List String) (args : List Actual) : Prop :=
  ∀ pair ∈ params.zip args, pair.2.label = none ∨ pair.2.label = some pair.1

theorem labels {params : List String} {args ordered : List Actual}
    (ok : arrange (params.map (·,Ty.atom "typeid" false)) args = some ordered) :
    alignedArgs params ordered := by
  induction params generalizing args ordered with
  | nil => simp [alignedArgs]
  | cons k ps ih =>
    cases args with
    | nil => simp [arrange] at ok
    | cons a rest =>
      simp only [List.map_cons,arrange] at ok
      split at ok
      · rename_i unlabeled
        simp [bind,Option.bind_eq_some_iff] at ok
        obtain ⟨ys,e,rfl⟩ := ok
        intro pair mem
        rcases List.mem_cons.mp mem with rfl|m
        · exact .inl (by simpa using unlabeled)
        · exact ih e _ m
      · simp only [bind,Option.bind_eq_some_iff] at ok
        obtain ⟨_,_,ok⟩ := ok
        split at ok <;> simp [Option.bind_eq_some_iff] at ok
        rename_i item only
        obtain ⟨ys,e,rfl⟩ := ok
        intro pair mem
        rcases List.mem_cons.mp mem with rfl|m
        · have chosen : item ∈ (a::rest).filter (fun v => v.label == some k) :=
            by rw [only]; simp
          exact .inr (eq_of_beq (List.mem_filter.mp chosen).2)
        · exact ih e _ m

theorem parameterOrder {site params xs t} (ok : instantiateRecord site params xs = some t) :
    ∃ (ordered : List Actual) (args : Ty), ordered.Perm xs ∧ alignedArgs params ordered ∧
      t = .record site args ∧
      ThorFrontStructure.unpack params args = some (params.zip (ordered.map Actual.ty)) := by
  simp [instantiateRecord,Option.bind_eq_some_iff] at ok
  obtain ⟨ordered,h,args,g,rfl⟩ := ok
  exact ⟨ordered,args,conserved h,labels h,rfl,(ThorFrontStructure.roundTrip g).2⟩

-- An imported, uninstantiated struct can be aliased via a selector. At each
-- step resolve the spelling in the declaring file, retaining the original
-- struct site for identity and the written alias for the use-site link.
def nextAlias (c : Catalog) (d : Raw) : Option Raw := do
  let t::ts := d.payload | none
  let (some pkg,n,[]) ← qualified c d t ts | none
  lookup c.flags (request c d (some pkg) (str n)) c.ds

def recordOwner (c : Catalog) : Nat → Raw → Option Raw
  | 0,_ => none
  | n+1,d => if (tagOf d).isSome then some d
             else (nextAlias c d).bind (recordOwner c n)

inductive AliasPath (c : Catalog) : Raw → Raw → Prop where
  | here : (tagOf d).isSome → AliasPath c d d
  | step : nextAlias c d = some e → AliasPath c e owner → AliasPath c d owner

theorem recordPath {c n d owner} (h : recordOwner c n d = some owner) :
    AliasPath c d owner := by
  induction n generalizing d with
  | zero => contradiction
  | succ n ih =>
    rw [recordOwner] at h
    split at h
    · cases h; exact .here (by assumption)
    · obtain ⟨e,g,k⟩ := Option.bind_eq_some_iff.mp h
      exact .step g (ih k)

def enumeration (d : Raw) : Option (String × List String) := do
  let kw::l::ts := d.payload | none
  guard (tok kw "enum" && tok l "{")
  let (ns,[]) ← commaList "}" ThorFrontRead.member (ts.length+1) ts | none
  guard (!ns.isEmpty && decide ns.Nodup)
  return ("enum" ++ tag (d.site.1,kw.pos),ns)

-- Follow an alias at most once per declaration. A wrapper consumes tokens,
-- and following a name strictly decreases the remaining declaration budget.
def parseType (c : Catalog) (d : Raw) (names : List String)
    (follow : Raw → Option Ty) : Nat → Tokens → Option (Ty × Tokens)
  | 0,_ | _,[] => none
  | fuel+1,t::ts => do
    if tok t "$" then
      let a::rest := ts | none
      guard (identifier a.text && nextTo t a)
      return (.bind (str a),rest)
    if tok t "map" then
      let l::more := ts | none
      guard (tok l "[")
      let (k,r::tail) ← parseType c d names follow fuel more | none
      guard (tok r "]")
      let (v,rest) ← parseType c d names follow fuel tail
      return (.mapOf k v,rest)
    if tok t "^" then
      let (ty,r) ← parseType c d names follow fuel ts
      return (.wrap "^" ty,r)
    if tok t "[" then
      let a::tail := ts | none
      let (k,more) ← if tok a "]" then some ("[]",tail) else do
        let b::rest := tail | none
        guard (tok b "]" && (tok a "dynamic" || (a.text.all digit && (a.text.length == 1 || a.text.head? != some 48))))
        pure ("[" ++ str a ++ "]",rest)
      let (ty,r) ← parseType c d names follow fuel more
      return (.wrap k ty,r)
    if scalar (str t) then return (.atom (str t) false,ts)
    if names.contains (str t) then return (.use (str t),ts)
    let (pkg,name,rest) ← qualified c d t ts
    let found ← lookup c.flags (request c d pkg (str name)) c.ds
    if let some owner := recordOwner c c.ds.length found then
      let site ← tagOf owner
      let (params,_) ← recordHeader owner
      if !params.isEmpty then
        let l::tail := rest | none
        guard (tok l "(")
        let input := fun (xs : Tokens) => do
          let (label,start) := match xs with
            | a::b::r => if identifier a.text && tok b "=" then (some (str a),r) else (none,xs)
            | _ => (none,xs)
          let tok0::_ := start | none
          let (ty,r) ← parseType c d names follow fuel start
          return (Actual.mk (d.site.1,tok0.pos) ty label false,r)
        let (args,r) ← commaList ")" input tail.length tail
        return (← instantiateRecord site params args,r)
    return (← follow found,rest)

def alias (c : Catalog) : Nat → Raw → Option Ty
  | 0,_ => none
  | fuel+1,d => do
    if let some name := tagOf d then return .atom name false
    if let some (key,_) := enumeration d then return .atom key false
    let first::tail := d.payload | none
    let distinct := tok first "distinct"
    let input := if distinct then tail else d.payload
    let (ty,[]) ← parseType c d [] (alias c fuel) input.length input | none
    return if distinct then .nominal (tag (d.site.1,first.pos)) ty else ty

def typeAt (c : Catalog) (d : Raw) (names : List String) (ts : Tokens) :=
  parseType c d names (alias c c.ds.length) ts.length ts

theorem nominal {c d name} (h : tagOf d = some name) (fuel) :
    alias c (fuel+1) d = some (.atom name false) := by simp [alias,h]

-- Read x,y:T as two binders with distinct offsets and the same annotation.
def togetherWith (blank : Bool) : Tokens → Option (List Token × Tokens)
  | x::sep::tail => do
    guard (identifier x.text || (blank && tok x "_"))
    if tok sep ":" then return ([x],tail)
    guard (tok sep ",")
    let (xs,after) ← togetherWith blank tail
    return (x::xs,after)
  | _ => none

def together := togetherWith false

def record (c : Catalog) (d : Raw) : Option (String × ThorFrontStructure.Layout) := do
  let name ← tagOf d
  let (params,ts) ← recordHeader d
  let field := fun (xs : Tokens) => do
    let usingField := xs.head?.any (tok · "using")
    let (ns,tail) ← togetherWith (!usingField) (if usingField then xs.tail else xs)
    let (ty,r) ← typeAt c d params tail
    return (ns.map (fun n => ThorFrontStructure.Member.mk (str n) ty usingField),r)
  let (groups,[]) ← commaList "}" field ts.length ts | none
  let fs := groups.flatten
  guard (decide ((fs.map (·.name)).filter (· != "_")).Nodup)
  return (name,⟨params,fs⟩)

structure Fallback where
  lo : Nat
  hi : Nat
  ty : Ty
  term : ThorFrontConstant.Term

structure Group where
  fields : List (Nat × Field)
  handler : Option (String × Handler) := none
  captured : Option Lift := none
  valueName : Option String := none
  fallback : Option Fallback := none

-- Input and output groups share the grammar for labelled and bare slots.
def signatureGroup (c : Catalog) (d : Raw) (names : List String) (xs : Tokens) :
    Option (List Output × Tokens) := do
  if let some (ns,tail) := together xs then
    let (ty,r) ← typeAt c d names tail
    return (ns.map (fun n => Output.mk (some n) ty),r)
  let (ty,r) ← typeAt c d names xs
  return ([Output.mk none ty],r)

def outputs (c : Catalog) (d : Raw) (names : List String) (ts : Tokens) :
    Option (List Output × Tokens) := do
  if !ts.head?.any (tok · "-") then return ([],ts)
  let a::b::more := ts | none
  guard (tok b ">" && nextTo a b)
  if more.head?.any (tok · "(") then
    let (groups,r) ← commaList ")" (signatureGroup c d names) more.length more.tail
    guard (!groups.isEmpty)
    return (groups.flatten,r)
  let (ty,r) ← typeAt c d names more
  return ([⟨none,ty⟩],r)

def signatureAt (c : Catalog) (d : Raw) (names : List String) :
    Nat → Tokens → Option (Handler × List Output × Tokens)
  | 0,_ => none
  | fuel+1,ts => do
    let p::l::tail := ts | none
    guard ((tok p "proc" || tok p "fn") && tok l "(")
    let input := fun (xs : Tokens) => do
      let (labels,r) := (together xs).getD ([],xs)
      let (ty,cb,rest) ← (do
        if r.head?.any (fun a => tok a "proc" || tok a "fn") then
          let (sub,_,rest) ← signatureAt c d names fuel r
          pure (shape sub,some sub,rest)
        else
          if let a::b::tail := r then
            if tok a "." && tok b "." && nextTo a b then
              guard (labels.length ≤ 1)
              let (ty,rest) ← typeAt c d names tail
              return (Ty.wrap ".." ty,none,rest)
          let (ty,rest) ← typeAt c d names r
          pure (ty,none,rest))
      let slots := if labels.isEmpty then [Output.mk none ty] else
        labels.map fun a => Output.mk (some a) ty
      return (slots.map (·,cb),rest)
    let (groups,more) ← commaList ")" input (tail.length+1) tail
    let args := groups.flatten.map Prod.fst
    let (results,endTs) ← outputs c d names more
    for slots in [args,results] do
      let labels := slots.filterMap (fun o => o.label.map str)
      guard (labels.isEmpty || (labels.length == slots.length && decide labels.Nodup))
    guard (args.dropLast.all fun o => match o.ty with
      | .wrap ".." _ => false
      | _ => true)
    let nested := packed (groups.flatten.map Prod.snd)
    return (⟨(d.site.1,p.pos),tok p "fn",args.map Output.ty,results,nested⟩,args,endTs)

def handler (c : Catalog) (d : Raw) (names : List String) (x : Token)
    (literal : Bool) (ts : Tokens) : Option (Group × Tokens) := do
  let p::_ := ts | none
  let (h,args,endTs) ← signatureAt c d names ts.length ts
  let results := h.outputs
  let field := fun mode => [(x.pos,Field.mk (str x) (shape h) mode)]
  if literal then
    guard (h.nested.isEmpty && (packType h).isNone)
    let ns ← args.mapM Output.label
    guard (decide ((ns ++ results.filterMap Output.label).map str).Nodup)
    let brace::tail := endTs | none
    guard (tok brace "{")
    let (code,after) ← block 0 tail
    return (⟨field (.fallback h.site),some (str x,h),some ⟨h,ns,p,code⟩,none,none⟩,after)
  return (⟨field .required,some (str x,h),none,none,none⟩,endTs)

def parameter (c : Catalog) (d : Raw) (names values : List String) (ts : Tokens) :
    Option (Group × Tokens) := do
  let (ns,r) ← together ts
  if let [x] := ns then
    if r.head?.any (tok · "=") then return ← handler c d names x true r.tail
    if r.head?.any (fun p => tok p "fn" || tok p "proc") then
      return ← handler c d names x false r
  let (pack,start) := match r with
    | a::b::xs => if tok a "." && tok b "." && nextTo a b then (true,xs) else (false,r)
    | _ => (false,r)
  let (ty,tail) ← typeAt c d names start
  let make := fun mode => Group.mk (ns.map fun n => (n.pos,Field.mk (str n) ty mode)) none none none none
  if pack then return (make .variadic,tail)
  if tail.head?.any (tok · "=") then
    let _::x::xs := tail | none
    let (term,more) ← ThorFrontConstant.parse values tail.length 0 (x::xs)
    let last ← tail[tail.length-more.length-1]?
    let g := make (.fallback (d.site.1,x.pos))
    return ({g with fallback := some ⟨x.pos,last.pos+last.text.length,ty,term⟩},more)
  return (make .required,tail)

structure Body where
  owner : Raw
  start : Location
  fields : List (Nat × Field)
  handlers : List (String × Handler)
  captures : List Lift
  valueNames : List String
  fallbacks : List Fallback
  query : Option Query
  results : List Output
  names : List String
  condition : Option ThorFrontWhere.Pred
  code : Tokens

-- A dependent default may compose earlier callbacks. This is a type
-- query only. Reading the inner call must not add a runtime call edge.
structure Operand where
  ty : Ty
  names : List String
  callback : Option Handler

def queryArg (gs : List Group) : Nat → Tokens → Option (Operand × Tokens)
  | 0,_ | _,[] => none
  | fuel+1,v::tail => do
    guard (identifier v.text)
    let arg ← (gs.flatMap Group.fields).find? (fun x => x.2.name == str v)
    guard (arg.2.mode != .variadic)
    let cb := (gs.filterMap Group.handler).lookup (str v)
    if !tail.head?.any (tok · "(") then return (⟨arg.2.ty,[str v],cb⟩,tail)
    let h ← cb
    let (args,r) ← commaList ")" (queryArg gs fuel) tail.length tail.tail
    guard (h.inputs.length == args.length && h.outputs.length == 1 && (packType h).isNone)
    guard (acceptsChildren h (args.map Operand.callback))
    for (a,input) in args.zip h.inputs do
      guard (a.ty == input || a.ty == .bind (render input))
    return (⟨h.output,str v :: args.flatMap Operand.names,none⟩,r)

def query (c : Catalog) (d : Raw) (gs : List Group) (ts : Tokens) :
    Option (Query × (Nat × Field) × Tokens) := do
  let dollar::n::colon::ty::eq::ti::dot::intr::l::f::l2::more := ts | none
  guard (tok dollar "$" && identifier n.text && tok colon ":" && tok ty "typeid" &&
    tok eq "=" && tok dot "." && tok intr "result_type_of" && tok l "(" && tok l2 "(" &&
    nextTo dollar n && directoryOf c d (str ti) == some "runtime/intrinsics")
  let (result,r::tail) ← queryArg gs ts.length (f::l2::more) | none
  guard (tok r ")")
  let q := Query.mk (str n) (str f) result.names.tail result.ty
  let field := Field.mk q.name (.wrap "type:" q.result) (.fallback (d.site.1,ti.pos))
  return (q,(dollar.pos,field),tail)

def formals (c : Catalog) (d : Raw) (names : List String) :
    Nat → List Group → Tokens → Option (List Group × Option Query × Tokens)
  | 0,_,_ | _,_,[] => none
  | fuel+1,gs,t::ts => do
    if tok t ")" then return (gs,none,ts)
    if tok t "$" && ts[2]?.any (tok · "typeid") then
      let (q,f,tail) ← query c d gs (t::ts)
      let close::r := if tail.head?.any (tok · ",") then tail.tail else tail | none
      guard (tok close ")")
      return (gs ++ [{fields := [f]}],some q,r)
    let values := gs.filterMap Group.valueName
    let (g,sep::rest) ← (do
      if tok t "$" then
        let n::colon::ty::rest := ts | none
        guard (identifier n.text && nextTo t n && tok colon ":" && ["int","bool"].contains (str ty))
        let f := Field.mk (str n) (.atom (str ty) false) .required
        return (Group.mk [(t.pos,f)] none none (some (str n)) none,rest)
      parameter c d names values (t::ts)) | none
    if tok sep ")" then return (gs ++ [g],none,rest)
    guard (tok sep ",")
    formals c d names fuel (gs ++ [g]) rest

def paramTokens : Nat → Tokens → Tokens
  | _,[] => []
  | depth,t::ts =>
    if tok t ")" && depth == 0 then [] else
    t :: paramTokens (if tok t "(" then depth+1 else if tok t ")" then depth-1 else depth) ts

def procedure (c : Catalog) (d : Raw) : Option Body := do
  let p::l::ts := d.payload | none
  guard ((tok p "proc" || tok p "fn") && tok l "(")
  let params := paramTokens 0 ts
  let pairs := params.zip params.tail
  let names := pairs.filterMap fun (a,b) => if tok a "$" then some (str b) else none
  -- A value parameter must not double as a type variable. The typeid
  -- result query and variables introduced by an input type remain types.
  let constants := (pairs.zip (pairs.drop 2)).filterMap fun ((a,b),(colon,ty)) =>
    if tok a "$" && tok colon ":" && ["int","bool"].contains (str ty) then some (str b) else none
  guard (!names.any (fun n => constants.contains n && (names.count n > 1)))
  let types := names.filter (!constants.contains ·)
  let (groups,q,after) ← formals c d types ts.length [] ts
  let fs := groups.flatMap Group.fields
  let (results,r) ← outputs c d types after
  let labels := results.filterMap (fun o => o.label.map str)
  guard (decide (fs.map (fun f => f.2.name) ++ labels).Nodup)
  guard (labels.isEmpty || labels.length == results.length)
  let values := groups.filterMap Group.valueName
  let (condition,brace::body) ← if r.head?.any (tok · "where") then do
      let (pred,endTs) ← ThorFrontWhere.parse (typeAt c d types) values r.length 0 r.tail
      pure (some pred,endTs)
    else some (none,r) | none
  guard (tok brace "{" && body.getLast?.any (tok · "}"))
  return ⟨d,(d.site.1,p.pos),fs,groups.filterMap Group.handler,groups.filterMap Group.captured,
    values,groups.filterMap Group.fallback,q,results,names,condition,body⟩

structure World where
  catalog : Catalog
  records : ThorFrontStructure.Table
  bodies : List Body
  defs : List Definition

def assemble (c : Catalog) : Option World := do
  let activeDefs := c.ds.filter (fun d => active c.flags d.path)
  let records ← (activeDefs.filter (fun d => (tagOf d).isSome)).mapM (record c)
  guard (decide (records.map Prod.fst).Nodup)
  let routines := activeDefs.filter fun d => d.payload.head?.any fun p => tok p "proc" || tok p "fn"
  let groups := routines.filter fun d => d.payload[1]?.any (tok · "{")
  let bs ← (routines.filter (fun d => !d.payload[1]?.any (tok · "{"))).mapM (procedure c)
  let overloads ← groups.mapM fun d => do
    let (names,[]) ← commaList "}" ThorFrontRead.member d.payload.length (d.payload.drop 2) | none
    pure ({d with payload := Kind.group names} : Definition)
  let defs := bs.map fun b =>
    let out := (b.results.head?.map Output.ty).getD (.atom "void" false)
    let ty := match b.query with
      | some q => if out == .use q.name then q.result else out
      | none => out
    let sig : Signature := ⟨b.start,b.fields.map Prod.snd,ty⟩
    ({b.owner with payload := Kind.proc sig []} : Definition)
  for d in activeDefs do
    if (tagOf d).isNone && !routines.any (·.site == d.site) then
      guard ((alias c c.ds.length d).isSome || (recordOwner c c.ds.length d).isSome)
  return ⟨c,records,bs,defs ++ overloads⟩

theorem origin {c w b} (built : assemble c = some w) (mem : b ∈ w.bodies) :
    ∃ d ∈ c.ds, active c.flags d.path ∧ procedure c d = some b := by
  simp only [assemble,bind,Option.bind_eq_some_iff] at built
  obtain ⟨_,_,_,_,bs,parsed,_,_,_,_,eq⟩ := built
  cases eq
  change b ∈ bs at mem
  obtain ⟨d,found,ok⟩ := (ThorFrontPackage.image parsed b).mp mem
  simp only [List.mem_filter] at found
  exact ⟨d,found.1.1.1,found.1.1.2,ok⟩

end ThorFrontCatalog
