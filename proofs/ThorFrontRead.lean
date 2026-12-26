import ThorFrontLex
import ThorFrontScope
import ThorFrontDispatch

/- Independent reader of a declaration and call fragment. Each input file
   supplies its bytes and the resolved directory name. This is a signature
   and call projection. The reader visits static calls in
   both branches and each loop body, including initializers and defers.
   A call-free return can be opaque. Discovery supplies import aliases. -/
namespace ThorFrontRead
open ThorInput (Token Tokens Bytes word digit identifier)
open ThorFrontArguments ThorFrontFiles ThorFrontInfer ThorFrontDispatch

def str (t : Token) := String.ofList (t.text.map Char.ofNat)
def tok (t : Token) (s : String) := t.text == word s
def nextTo (a b : Token) := a.pos + a.text.length == b.pos

def typeExpr : Nat → Tokens → Option (Ty × Tokens)
  | 0,_ => none
  | n+1,t::rest => do
    if tok t "$" then
      let x::after := rest | none
      guard (identifier x.text && nextTo t x)
      return (.bind (str x),after)
    if tok t "^" then
      let (ty,after) ← typeExpr n rest
      return (.wrap "^" ty,after)
    if tok t "[" then
      let first::tail := rest | none
      if tok first "]" then
        let (ty,after) ← typeExpr n tail
        return (.wrap "[]" ty,after)
      let close::more := tail | none
      guard (tok first "dynamic" && tok close "]")
      let (ty,after) ← typeExpr n more
      return (.wrap "[dynamic]" ty,after)
    if numeric (str t) || tok t "bool" then return (.atom (str t) false,rest)
    guard (identifier t.text)
    return (.use (str t),rest)
  | _,_ => none

def commaList (stop : String) (parse : Tokens → Option (α × Tokens)) :
    Nat → Tokens → Option (List α × Tokens)
  | 0,_ => none
  | n+1,t::ts => do
    if tok t stop then return ([],ts)
    let (x,sep::tail) ← parse (t::ts) | none
    if tok sep stop then return ([x],tail)
    guard (tok sep ",")
    let (xs,rest) ← commaList stop parse n tail
    return (x::xs,rest)
  | _,[] => none

def param (file : Nat) (ts : Tokens) : Option (Field × Tokens) := do
  let n::colon::tail := ts | none
  guard (identifier n.text && tok colon ":")
  let (variadic,start) := match tail with
    | a::b::xs => if tok a "." && tok b "." && nextTo a b then (true,xs) else (false,tail)
    | _ => (false,tail)
  let (ty,rest) ← typeExpr start.length start
  if variadic then return (⟨str n,ty,.variadic⟩,rest)
  if rest.head?.any (tok · "=") then
    let _::d::after := rest | none
    guard (d.text.all digit || tok d "true" || tok d "false")
    return (⟨str n,ty,.fallback (file,d.pos)⟩,after)
  return (⟨str n,ty,.required⟩,rest)

def member (ts : Tokens) : Option (String × Tokens) := do
  let n::rest := ts | none
  guard (identifier n.text)
  return (str n,rest)

abbrev Imports := List (String × String)

-- A subexpression binds the type of its unique source occurrence.
-- Its internal name cannot be a source identifier.
def slot (start : Nat) := "@" ++ toString start

theorem separate (i) : identifier (word (slot i)) = false := by
  simp [identifier, word, slot, ThorInput.letter]

structure Tree where
  children : List Call
  root : Call

def emit (tree : Tree) := tree.children ++ [tree.root]

def nested (tree : Tree) (label : Option String) : List Call × Actual :=
  let key := slot tree.root.pos.2
  (tree.children ++ [{ tree.root with save := some key }],
    ⟨tree.root.pos,.prior key,label,false⟩)

theorem origin (tree label) :
    (nested tree label).1.map Call.pos = (emit tree).map Call.pos ∧
    (nested tree label).2.site = tree.root.pos ∧
    (nested tree label).2.ty = .prior (slot tree.root.pos.2) := by
  simp [nested, emit]

theorem linkedResult {env : Params} {tree : Tree} {ty}
    (h : env.lookup (slot tree.root.pos.2) = some ty) (label) :
    fill env (nested tree label).2 = some ⟨tree.root.pos,ty,label,false⟩ := by
  exact forwarded h _ _ _

def argument (file : Nat) (ps : Params) (inner : Tokens → Option (Tree × Tokens))
    (ts : Tokens) : Option ((List Call × Actual) × Tokens) := do
  let (label,args) ← match ts with
    | n::eq::xs =>
      if tok eq "=" then do
        guard (identifier n.text)
        some (some (str n),xs)
      else some (none,ts)
    | _ => none
  let (spread,args) := match args with
    | a::b::xs => if tok a "." && tok b "." && nextTo a b then (true,xs) else (false,args)
    | _ => (false,args)
  let x::tail := args | none
  if tail.head?.any (fun t => tok t "(" || tok t ".") then
    let (sub,rest) ← inner args
    let (children,value) := nested sub label
    return ((children,{value with spread}),rest)
  let ty ← if x.text.all digit then some (Ty.atom "int" true)
    else if tok x "true" || tok x "false" then some (Ty.atom "bool" true)
    else ps.lookup (str x)
  return (([],⟨(file,x.pos),ty,label,spread⟩),tail)

def expression (file : Nat) (imports : Imports) (ps : Params) :
    Nat → Tokens → Option (Tree × Tokens)
  | 0,_ => none
  | fuel+1,head::rest => do
    guard (identifier head.text && (ps.lookup (str head)).isNone)
    let (q,name,tail) ← match rest with
      | dot::field::more =>
        if tok dot "." then do
          guard (identifier field.text)
          let dir ← imports.lookup (str head)
          some (some dir,str field,more)
        else some (none,str head,rest)
      | _ => none
    let l::more := tail | none
    guard (tok l "(")
    let arg := argument file ps (expression file imports ps fuel)
    let (args,after) ← commaList ")" arg more.length more
    return (⟨args.flatMap Prod.fst,⟨(file,head.pos),name,q,args.map Prod.snd,none⟩⟩,after)
  | _,[] => none

-- Condition calls and both runtime arms are static query sites. Traversing a
-- loop once describes its syntax, not the number of runtime evaluations.
def conditionCalls (file : Nat) (imports : Imports) (ps : Params)
    (ts : Tokens) : Option (List Call × Tokens) := do
  let args := if ts.head?.any (tok · "!") then ts.drop 1 else ts
  if let some (tree,after) := expression file imports ps args.length args then
    return (emit tree,after)
  let t::rest := args | none
  guard ((ps.lookup (str t)).isSome || tok t "true" || tok t "false")
  return ([],rest)

def calls (file : Nat) (imports : Imports) (scope : ThorFrontScope.Scope)
    (returning : Bool) : Nat → Tokens → Option (List Call × Tokens)
  | 0,_ => none
  | fuel+1,t::ts => do
    let ps := ThorFrontScope.visible scope
    if tok t "}" then return ([],ts)
    if tok t ";" || tok t "break" || tok t "continue" then
      return ← calls file imports scope returning fuel ts
    if tok t "if" || tok t "for" || tok t "{" then
      let (head,brace::body) ← if tok t "{" then some ([],t::ts)
        else if tok t "for" && ts.head?.any (tok · "{") then some ([],ts)
        else conditionCalls file imports ps ts | none
      guard (tok brace "{")
      let child := ThorFrontScope.enter scope
      let (yes,rest) ← calls file imports child returning fuel body
      let (no,tail) ← match rest with
        | e::l::more =>
          if tok t "if" && tok e "else" then do
            guard (tok l "{")
            calls file imports child returning fuel more
          else some ([],rest)
        | _ => some ([],rest)
      let (later,after) ← calls file imports scope returning fuel tail
      return (head ++ yes ++ no ++ later,after)
    if tok t "return" || tok t "defer" then
      let (cs,after) ← match expression file imports ps ts.length ts with
        | some (tree,rest) => some (emit tree,rest)
        | none => do
          let raw := ts.takeWhile fun x => !tok x ";" && !tok x "}"
          guard (tok t "return" && (raw.isEmpty != returning) &&
            !raw.any fun x => tok x "(" || tok x "{")
          some ([],ts.drop raw.length)
      guard (after.head?.any fun x => tok x ";" || tok x "}")
      let (others,rest) ← calls file imports scope returning fuel after
      return (cs ++ others,rest)
    let (save,args) ← if ts.head?.any (fun x => tok x "(" || tok x ".") then
        some (none,t::ts)
      else if tok t "_" then do
        let eq::tail := ts | none
        guard (tok eq "=")
        some (none,tail)
      else do
        let colon::assign::tail := ts | none
        guard (identifier t.text && tok colon ":" && (tok assign "=" || tok assign ">") &&
          nextTo colon assign)
        some (some (slot t.pos),tail)
    let (tree,after) ← expression file imports ps args.length args
    guard (after.head?.any fun x => tok x ";" || tok x "}")
    let env ← match save with
      | none => some scope
      | some key => ThorFrontScope.declare scope (str t) (.prior key)
    let (others,endTs) ← calls file imports env returning fuel after
    return (emit {tree with root := {tree.root with save}} ++ others,endTs)
  | _,[] => none


def procedure (file : Nat) (imports : Imports) (ts : Tokens) : Option (Kind × Tokens) := do
  let p::left::tail := ts | none
  guard (tok p "proc")
  if tok left "{" then
    let (names,after) ← commaList "}" member tail.length tail
    return (.group names,after)
  guard (tok left "(")
  let (fields,first::after) ← commaList ")" (param file) tail.length tail | none
  let ps := fields.map fun field => (field.name, if field.mode == .variadic then Ty.wrap "[]" field.ty else field.ty)
  guard ((ps.map Prod.fst).eraseDups.length == ps.length)
  if tok first "{" then
    let (cs,rest) ← calls file imports ⟨[],ps⟩ false (after.length+1) after
    return (.body ps cs,rest)
  let arrow::more := after | none
  guard (tok first "-" && tok arrow ">" && nextTo first arrow)
  let (ty,brace::body) ← typeExpr more.length more | none
  guard (tok brace "{")
  let (cs,rest) ← calls file imports ⟨[],ps⟩ true (body.length+1) body
  return (.proc ⟨(file,p.pos),fields,ty⟩ cs,rest)

def boolean (t : Token) : Option Bool :=
  if tok t "true" then some true else if tok t "false" then some false else none

def condition : Tokens → Option (Cond × Tokens)
  | [] => none
  | first::rest => do
    if tok first "!" then
      let (c,ts) ← condition rest
      return (.neg c,ts)
    if tok first "#" then
      let config::l::key::comma::fallback::r::ts := rest | none
      guard (tok config "config" && nextTo first config && tok l "(" &&
        identifier key.text && tok comma "," && tok r ")")
      return (.config (str key) (← boolean fallback),ts)
    return (.lit (← boolean first),rest)

-- This is the *lookup* boundary only. The subsequent check of package
-- privacy at an external call is separate from candidate construction.
def visibility (fileOnly : Bool) (ts : Tokens) : Option (Bool × Tokens) := do
  if ts.head?.any (tok · "@") then
    let _::l::attr::next::tail := ts | none
    guard (tok l "(" && tok attr "private")
    if tok next ")" then return (false,tail.dropWhile (tok · ";"))
    let arg::r::rest := tail | none
    guard (tok next "=" && (tok arg "\"file\"" || tok arg "\"package\"") && tok r ")")
    return (tok arg "\"file\"",rest.dropWhile (tok · ";"))
  return (fileOnly,ts)

theorem explicitVisibility {ts : Tokens} (attr : ts.head?.any (tok · "@") = true) :
    visibility true ts = visibility false ts := by
  simp [visibility,attr]

theorem inheritedVisibility {ts : Tokens} (plain : ts.head?.any (tok · "@") = false)
    (fileOnly : Bool) : visibility fileOnly ts = some (fileOnly,ts) := by
  simp [visibility,plain]

def defs (file : Nat) (pkg : String) (imports : Imports) (fileOnly : Bool) :
    Nat → ThorFrontFiles.Path → Tokens → Option (List Definition × Tokens)
  | 0,_,_ => none
  | _+1,path,[] => if path.isEmpty then some ([],[]) else none
  | fuel+1,path,t::ts => do
    if tok t "}" then
      guard (!path.isEmpty)
      return ([],ts)
    if tok t ";" then return ← defs file pkg imports fileOnly fuel path ts
    if tok t "when" then
      let (cond,l::body) ← condition ts | none
      guard (tok l "{")
      let (yes,tail) ← defs file pkg imports fileOnly fuel ((cond,true)::path) body
      let (no,after) ← match tail with
        | a::b::rest => if tok a "else" && tok b "{" then
            defs file pkg imports fileOnly fuel ((cond,false)::path) rest else some ([],tail)
        | _ => some ([],tail)
      let (more,endTs) ← defs file pkg imports fileOnly fuel path after
      return (yes ++ no ++ more,endTs)
    let (priv,name::a::b::rest) ← visibility fileOnly (t::ts) | none
    guard (identifier name.text && tok a ":" && tok b ":" && nextTo a b)
    let (k,tail) ← procedure file imports rest
    let (more,endTs) ← defs file pkg imports fileOnly fuel path tail
    return (⟨(file,name.pos),pkg,str name,priv,path,k⟩::more,endTs)

def imports : Tokens → Option (List String × Tokens)
  | t::p::semi::ts => do
    if !tok t "import" then return ([],t::p::semi::ts)
    guard (p.text.head? == some 34 && p.text.getLast? == some 34 && tok semi ";")
    let name := p.text.tail.dropLast
    guard (identifier name)
    let (more,after) ← imports ts
    return (String.ofList (name.map Char.ofNat)::more,after)
  | ts => some ([],ts)

abbrev File := String × Bytes

def parse (file : File) (i : Nat) : Option (List Definition) := do
  let tag := word "#+private file\n"
  let fileOnly := file.2.take tag.length == tag
  let start := if fileOnly then tag.length else 0
  let pkg::n::semi::ts ← ThorFrontLex.scan (file.2.drop start) start | none
  guard (tok pkg "package" && tok n file.1 && tok semi ";")
  let (paths,rest) ← imports ts
  let (ds,[]) ← defs i file.1 (paths.map fun p => (p,p)) fileOnly (rest.length+1) [] rest | none
  return ds

def read (files : List File) :=
  (files.zipIdx.mapM fun (file,i) => parse file i).map List.flatten

def replay (files : List File) (flags : List Flags) : Option (List (List Observation)) :=
  (read files).bind fun ds =>
    if flags.all (fun f => complete f ds) then some (flags.map (fun f => run f ds)) else none

def accepts (files : List File) (flags : List Flags) (reports : List (List Observation)) :=
  decide (replay files flags = some reports)

theorem exact {files flags reports} : accepts files flags reports = true ↔
    ∃ ds, read files = some ds ∧ (∀ f ∈ flags, complete f ds = true) ∧
      flags.map (fun f => run f ds) = reports := by
  cases r : read files with
  | none => simp [accepts,replay,r]
  | some ds =>
    by_cases ok : flags.all (fun f => complete f ds) = true
    · simp [accepts,replay,r]
    · have no := mt List.all_eq_true.mpr ok
      simp [accepts,replay,r,no]

theorem unique {files flags a b} (h : accepts files flags a = true)
    (g : accepts files flags b = true) : a = b := by
  simp only [accepts,decide_eq_true_eq] at h g
  exact Option.some.inj (h.symm.trans g)

theorem changed {files flags a b} (h : accepts files flags a = true)
    (diff : b ≠ a) : accepts files flags b = false := by
  simp only [accepts,decide_eq_true_eq] at h
  simp [accepts,h,Ne.symm diff]

-- Relate the components of one observed winning plan all the way back
-- to a particular source read, configuration and active call. A selected
-- member can be private in the file defining an exported overload group.
def Justified (ds : List Definition) (f : Flags) (o : Observation) (p : Selected) : Prop :=
  ∃ owner ∈ ds, active f owner.path = true ∧
  ∃ typed, flow f ds owner.pkg [] (bodyCalls owner.payload) = some typed ∧
  ∃ c ∈ typed, o = observe f ds owner.pkg c ∧
  ∃ d : Definition,
    lookup f ⟨c.pos.1,c.qualifier.getD owner.pkg,c.name,c.qualifier.isSome⟩ ds = some d ∧
    d.name = c.name ∧ active f d.path = true ∧
    (d.localOnly = true → c.qualifier.isSome = false ∧ d.site.1 = c.pos.1) ∧
    ∃ winner : Choice, winner.signature ∈ members f ds d ∧
      plan winner.signature c.args = some winner ∧ project winner = p ∧
      winner.args.Perm c.args ∧
      output winner.subst winner.signature = some winner.result ∧
      (∀ pair ∈ pairs winner.groups,
        ∃ n, weight winner.subst pair.1 pair.2 = some n) ∧
      ∀ s ∈ members f ds d, ∀ other, plan s c.args = some other → other.score ≤ winner.score

theorem linked {ds f o p} (ho : o ∈ run f ds) (hp : p ∈ o.plans) : Justified ds f o p := by
  obtain ⟨owner,member,fromBody⟩ := List.mem_flatMap.mp ho
  obtain ⟨typed,fromFlow,fromCall⟩ := List.mem_flatMap.mp fromBody
  simp only [Option.mem_toList,resolved] at fromFlow
  split at fromFlow
  · rename_i enabled
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp fromCall
    refine ⟨owner,member,enabled,typed,fromFlow,c,hc,rfl,?_⟩
    unfold observe at hp
    cases target : lookup f ⟨c.pos.1,c.qualifier.getD owner.pkg,c.name,c.qualifier.isSome⟩ ds with
    | none => simp [target,select,winners] at hp
    | some d =>
      have vis := visible target
      refine ⟨d,rfl,vis.2.1,vis.2.2.1,vis.2.2.2,?_⟩
      simp only [target,Option.toList_some,List.flatMap_singleton] at hp
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hp
      obtain ⟨ok,best⟩ := exactWinners.mp hw
      obtain ⟨s,hs,planOk⟩ := List.mem_filterMap.mp ok
      obtain ⟨rfl,_,_,perm,_,result,matched⟩ := checked planOk
      refine ⟨w,hs,planOk,rfl,perm,result,matched,?_⟩
      intro sig mem alt acceptsAlt
      exact best alt (List.mem_filterMap.mpr ⟨sig,mem,acceptsAlt⟩)
  · cases fromFlow; simp at fromCall

theorem certificate {files flags reports} {i : Nat} {f observations} {o : Observation} {p : Selected}
    (valid : accepts files flags reports = true)
    (config : flags[i]? = some f) (atIndex : reports[i]? = some observations)
    (row : o ∈ observations) (choice : p ∈ o.plans) :
    ∃ ds, read files = some ds ∧ Justified ds f o p := by
  obtain ⟨ds,parsed,_,rfl⟩ := exact.mp valid
  rw [List.getElem?_map,config,Option.map_some] at atIndex
  cases atIndex
  exact ⟨ds,parsed,linked row choice⟩


end ThorFrontRead
