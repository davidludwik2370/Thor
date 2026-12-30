import ThorSteps

/- A closed input production for Stage 4. Recompute bindings, loop
   targets, captures, locations, both result modes and all replacement
   bytes in Lean. The producer proposes only a fresh hexadecimal salt. -/
namespace ThorStructured
open ThorInput ThorValues ThorTree ThorSteps
abbrev Names := List (Bytes × Nat)

structure UnitEnv where
  raw : Bytes
  pre : Bytes
  named : Bool
  tailAllowed : Bool
  ranges : List Nat

structure Output where
  edits : List Edit := []
  helper : Bytes := []
  numeric : Bool := false
  extrema : Bool := false
  intrinsics : Bool := false

def merge (x y : Output) : Output :=
  ⟨x.edits ++ y.edits,x.helper ++ y.helper,x.numeric || y.numeric,
    x.extrema || y.extrema,x.intrinsics || y.intrinsics⟩

structure Parsed where
  tree : Tree
  lo : Nat
  hi : Nat
  out : Output := {}
  typed : Bool := true

def spanOf (u : UnitEnv) (x : Parsed) : Option Bytes := do
  let rendered ← applyEdits ((u.raw.drop x.lo).take (x.hi-x.lo)) x.lo x.out.edits
  return rendered

def replaceWith (a b : Parsed) (e : Tree) (v : Bytes) : Parsed :=
  ⟨e,a.lo,b.hi,{merge a.out b.out with edits := [⟨a.lo,b.hi,v⟩]},true⟩

def basic (names : Names) (x : Token) : Option Parsed := do
  let hi := x.pos+x.text.length
  if x.text.all digit then
    guard (!x.text.isEmpty && x.text.length ≤ 9 && (x.text.length == 1 || x.text.head? != some 48))
    return ⟨.leaf (.literal x.text),x.pos,hi,{},false⟩
  let i ← names.lookup x.text
  return ⟨.leaf (.localRef i),x.pos,hi,{},true⟩

def atom (u : UnitEnv) (names : Names) : Tokens → Option (Parsed × Tokens)
  | [] => none
  | x::ts => do
    let hi := x.text == word "max"
    if hi || x.text == word "min" then
      let a::rest ← pop [91] (← op 42 42 (← pop [40] ts)) | none
      let b::rest ← pop [44] rest | none
      let close::rest ← pop [93] rest | none
      guard (close.text == [41])
      let m ← basic names a
      let n ← basic names b
      guard m.typed
      let txt := u.pre ++ word "sequence." ++ x.text ++ word "_array(([2]type_of(" ++
        u.pre ++ word "default_value(" ++ a.text ++ word ")){" ++ a.text ++
        word ", " ++ b.text ++ word "}))"
      let data := Tree.op (.pack 2 1) (.pair m.tree n.tree) (.literal [])
      let e := Tree.op (.extreme hi false) data (.literal [])
      let endPos := close.pos+1
      return (⟨e,x.pos,endPos,{edits := [⟨x.pos,endPos,txt⟩], extrema := true},true⟩,rest)
    return (← basic names x,ts)

def relation (ts : Tokens) : Option (Compare × Bytes × Tokens) := do
  if let some r := op 60 61 ts then return (.le,word "<=",r)
  if let some r := op 62 61 ts then return (.ge,word ">=",r)
  if let some r := op 33 61 ts then return (.ne,word "!=",r)
  if let some r := op 61 61 ts then return (.eq,word "==",r)
  if let some r := pop [60] ts then return (.lt,[60],r)
  return (.gt,[62], ← pop [62] ts)

def factor (u : UnitEnv) (names : Names) (ts : Tokens) : Option (Parsed × Tokens) := do
  let (a,r) ← atom u names ts
  if let some rest := op 42 42 r then
    let (b,fin) ← atom u names rest
    guard (a.typed || b.typed)
    let x ← spanOf u a
    let y ← spanOf u b
    let cast := word "(type_of(" ++ u.pre ++ word "default_value(true ? (" ++ x ++
      word ") : (" ++ y ++ word "))))("
    let call := u.pre ++ word "numeric.power(" ++ cast ++ x ++ word "), " ++
      cast ++ y ++ word "))"
    let p := replaceWith a b (.op (.power ⟨63,true⟩ false) a.tree b.tree) call
    return ({p with out.numeric := true},fin)
  return (a,r)

def binary (u : UnitEnv) (names : Names) (ts : Tokens) : Option (Parsed × Tokens) := do
  let (a,r) ← factor u names ts
  if let sign::rest := r then
    if sign.text == [43] || sign.text == [45] then
      let (b,fin) ← factor u names rest
      let tree := Tree.op (.add ⟨63,true⟩ (sign.text == [45])) a.tree b.tree
      return (⟨tree,a.lo,b.hi,merge a.out b.out,a.typed || b.typed⟩,fin)
  return (a,r)

def condition (u : UnitEnv) (names : Names) (ts : Tokens) : Option (Parsed × Tokens) := do
  let (a,r) ← binary u names ts
  let (cmp,_,r) ← relation r
  let (b,r) ← binary u names r
  return (⟨.op (.relation cmp) a.tree b.tree,a.lo,b.hi,merge a.out b.out,true⟩,r)

-- Each parenthesized branch consumes a new pair of source delimiters.
-- Use a token count for reading only, never for running the decoded loop.
def value (u : UnitEnv) (names : Names) : Nat → Tokens → Option (Parsed × Tokens)
  | 0,_ => none
  | fuel+1,ts => do
    let part := fun input => do
      if let t::more := input then
        if t.text == [40] then
          let (a,tail) ← value u names fuel more
          let z::rest := tail | none
          guard (z.text == [41])
          return ({a with lo := t.pos, hi := z.pos+1},rest)
      binary u names input
    let (a,r) ← part ts
    if let some t := pop (word "if") r then
      let (g,r) ← condition u names t
      let (b,r) ← part (← pop (word "else") r)
      let txt := word "((" ++ (← spanOf u g) ++ word ") ? (" ++ (← spanOf u a) ++
        word ") : (" ++ (← spanOf u b) ++ word "))"
      let p := replaceWith a b (.cond g.tree a.tree b.tree) txt
      return ({p with out := merge p.out {g.out with edits := []}},r)
    return (a,r)

def casesOf (tag : Bytes) : Nat → Tokens → Option (Tree × Bytes × Token × Tokens)
  | 0,_ => none
  | fuel+1,ts => do
    let more ← pop (word "case") ts
    if let some other := pop [58] more then
      let a::r := other | none
      let v ← basic [] a
      let z::rest := (pop [59] r).getD r | none
      guard (z.text == [125])
      return (v.tree,word "case :\nreturn " ++ a.text ++ [10],z,rest)
    let (cmp,rel,b::rest) ← relation more | none
    guard (rel != word "==")
    let a::r ← pop [58] rest | none
    let bound ← basic [] b
    let v ← basic [] a
    let (tail,txt,z,r) ← casesOf tag fuel (← pop [59] r)
    return (.arm cmp bound.tree v.tree tail,word "case ((" ++ tag ++ word ") " ++
      rel ++ word " (" ++ b.text ++ word ")):\nreturn " ++ a.text ++ [10] ++ txt,z,r)

def selection (u : UnitEnv) (names : Names) (writable : List Nat) (fuel : Nat) (t : Token)
    (ts : Tokens) : Option (Parsed × Tokens) := do
  let x::more := ts | none
  let sel ← basic names x
  let id ← names.lookup x.text
  let ref := writable.contains id
  guard (sel.typed && !u.named)
  let p := u.pre
  let tag := p ++ word "owned_switch_selector_1"
  let (arms,txt,z,rest) ← casesOf tag fuel (← pop [123] more)
  guard (txt != [] && !(word "case :").isPrefixOf txt)
  let f := p ++ word "switch_" ++ decimal t.pos ++ [95] ++ decimal (z.pos+1)
  let cap := p ++ word "capture_0"
  let res := p ++ word "Result_0"
  let h := [10] ++ f ++ word " :: proc \"odin\"(" ++ cap ++ word ": $" ++ p ++
    word "Capture_0, $" ++ res ++ word ": typeid) -> (" ++ res ++ word ") {\n" ++ tag ++
    word " := (" ++ cap ++ (if ref then [94] else []) ++ word ")\nif false {switch " ++ tag ++
    word " {\ncase:\n}}\nswitch  {\n" ++ txt ++ word "}\n\n}\n"
  let arg := if ref then [38,40] ++ x.text ++ [41] else x.text
  let call := f ++ [40] ++ arg ++ word ", int)"
  return (⟨.switch sel.tree arms,t.pos,z.pos+1,{helper := h, edits := [⟨t.pos,z.pos+1,call⟩]},true⟩,rest)

def fresh (env : Names) (s : Bytes) :=
  identifier s && (env.lookup s).isNone && !["max","min","type_of","work","main"].any (word · == s)

structure Scope where
  names : Names
  writable : List Nat
  label : Nat

def store (u : UnitEnv) (s : Scope) (fuel : Nat) (later : Bool)
    (x : Token) (ts : Tokens) : Option (Block × Scope × Output × Tokens) := do
  let id := x.pos+3
  if let some rest := op 58 61 ts then
    guard (!later && fresh s.names x.text)
    let (e,r) ← value u s.names fuel rest
    let more := {s with names := (x.text,id)::s.names,writable := id::s.writable}
    return (.write [.localRef id] e.tree,more,e.out,r)
  let i ← s.names.lookup x.text
  guard (s.writable.contains i && !(later && i == 2))
  let lhs := Tree.leaf (.localRef i)
  if let some rest := pop [61] ts then
    let (e,r) ← value u s.names fuel rest
    return (.write [.localRef i] e.tree,s,e.out,r)
  let sub := (op 45 61 ts).isSome
  let rest ← op (if sub then 45 else 43) 61 ts
  let (e,r) ← value u s.names fuel rest
  return (.write [.localRef i] (.op (.add ⟨63,true⟩ sub) lhs e.tree),s,e.out,r)

def interval (u : UnitEnv) (s : Scope) (t : Token) (ts : Tokens) :
    Option (Scope × Tree × Bool × Output × Tokens) := do
  let i::more := ts | none
  guard (fresh s.names i.text)
  let ty::more ← pop [58] more | none
  guard (ty.text == word "int")
  let a::more ← pop (word "in") more | none
  let rel::b::brace::rest ← op 46 46 more | none
  guard ((rel.text == [60] || rel.text == [61]) && rel.pos == a.pos+a.text.length+2 &&
    brace.text == [123])
  let low ← basic s.names a
  let high ← basic s.names b
  guard (low.typed && high.typed)
  let f := u.pre ++ word "loop_bound_" ++ decimal t.pos
  let h := [10] ++ f ++ word " :: proc \"contextless\"($T: typeid, value: T) -> T {return value}\n"
  let m := u.pre ++ word "meta.type_is_"
  let check := [40] ++ m ++ word "integer(int) || " ++ m ++ word "float(int))"
  let arg := fun x => f ++ word "(int, " ++ x ++ [41]
  let ordinal := u.ranges.idxOf t.pos
  let txt := word "{\n#assert(" ++ check ++ word ", \"" ++ u.pre ++ word "expression_error_" ++
    decimal ty.pos ++ [95] ++ decimal ordinal ++ word "_end\")\nwhen " ++ check ++ word " {\nfor " ++ i.text ++
    word " in " ++ arg a.text ++ word ".." ++ rel.text ++ arg b.text ++ word " {"
  let env := {s with label := t.pos, names := (i.text,i.pos+3)::s.names}
  return (env,.pair low.tree high.tree,rel.text == [61],
    {helper := h,edits := [⟨t.pos,brace.pos+1,txt⟩],intrinsics := true},rest)

def boundary (r : Tokens) : Option Tokens := do
  if let some ts := pop [59] r then return ts
  guard ((pop [125] r).isSome)
  return r

structure Body where
  stmt : Block
  out : Output
  returns : Bool
  close : Token
  rest : Tokens

-- Support declarations belong to the nearest lexical block. The error
-- marker ordinal, on the other hand, is shared by all typed loops in
-- this input production. No other admitted operation allocates a marker.
def localize (pos : Nat) (out : Output) : Output :=
  if out.helper.isEmpty then out else
    {out with helper := [],edits := ⟨pos,pos,out.helper⟩::out.edits}

def rangeSites : Tokens → List Nat
  | [] => []
  | t::ts =>
    let more := rangeSites ts
    if t.text == word "for" && (ts.drop 1).head?.any (·.text == [58]) then t.pos::more
    else more

def suite (u : UnitEnv) : Nat → Scope → Tokens → Option Body
  | 0,_,_ | _,_,[] => none
  | n+1,s,t::ts => do
    if t.text == [125] then return ⟨.nothing,{},false,t,ts⟩
    if t.text == word "return" then
      let (b,out,r) ← (do
        if u.named && (boundary ts).isSome then return (Block.naked,{},ts)
        let (e,r) ← if ts.head?.any (·.text == word "switch") then
            selection u s.names s.writable n (← ts.head?) ts.tail
          else value u s.names n ts
        return (Block.leave e.tree,e.out,r))
      let z::r ← boundary r | none
      guard (z.text == [125])
      return ⟨b,out,true,z,r⟩
    if t.text == word "break" || t.text == word "continue" then
      guard (s.label != 0)
      let z::r ← boundary ts | none
      guard (z.text == [125])
      return ⟨.jump (t.text == word "break") s.label,{},false,z,r⟩
    if u.tailAllowed && (op 58 61 ts).isNone && (pop [61] ts).isNone &&
        (op 43 61 ts).isNone && (op 45 61 ts).isNone &&
        t.text != word "if" && t.text != word "for" && t.text != word "defer" then
      let (e,r) ← if t.text == word "switch" then selection u s.names s.writable n t ts
                  else value u s.names n (t::ts)
      let z::r ← boundary r | none
      guard (z.text == [125])
      let ins := Edit.mk t.pos t.pos (word "return ")
      return ⟨.tail e.tree,{e.out with edits := ins::e.out.edits},true,z,r⟩
    let isFor := t.text == word "for"
    if isFor && (ts.drop 1).head?.any (·.text == [58]) then
      let (env,ends,closed,edits,r) ← interval u s t ts
      let sub ← suite {u with tailAllowed := false} n env r
      let tail ← suite u n s (← boundary sub.rest)
      let i ← env.names.head?
      let stmt := Block.range t.pos i.2 ends closed sub.stmt
      let close := sub.close.pos+1
      let first ← edits.edits.head?
      let out := merge (merge edits (localize first.stop sub.out)) {edits := [⟨close,close,word "\n}\n}"⟩]}
      return {tail with stmt := .chain stmt tail.stmt, out := merge out tail.out}
    if t.text == word "if" || isFor then
      let (cond,r) ← condition u s.names ts
      let env := if isFor then {s with label := t.pos} else s
      let brace ← r.head?
      let sub ← suite {u with tailAllowed := false} n env (← pop [123] r)
      let (alt,altOut,ends,r) ← (do
        if let some more := pop (word "else") sub.rest then
          guard (!isFor)
          let other ← more.head?
          let alt ← suite {u with tailAllowed := false} n s (← pop [123] more)
          return (alt.stmt,localize (other.pos+1) alt.out,alt.returns,alt.rest)
        return (Block.nothing,{},false,sub.rest))
      let tail ← suite u n s (← boundary r)
      let stmt := if isFor then Block.loop t.pos cond.tree sub.stmt .nothing
                  else Block.branch cond.tree sub.stmt alt
      let out := merge (merge cond.out (localize (brace.pos+1) sub.out)) (merge altOut tail.out)
      return {tail with stmt := .chain stmt tail.stmt, out := out, returns := (sub.returns && ends) || tail.returns}
    let later := t.text == word "defer"
    let x::r := if later then ts else t::ts | none
    let (b,env,out,r) ← store u s n later x r
    let tail ← suite u n env (← boundary r)
    let stmt := if later then Block.later b tail.stmt else Block.chain b tail.stmt
    return {tail with stmt,out := merge out tail.out}

def header (ts : Tokens) : Option (Scope × Bool × Token × Token × Tokens) := do
  let r ← pop [59] (← pop (word "main") (← pop (word "package") ts))
  let f::r := r | none
  guard (fresh [] f.text || f.text == word "work")
  let kind::r ← op 58 58 r | none
  guard (kind.text == word "fn" || kind.text == word "proc")
  let r ← pop [40] r
  let x::r := r | none
  let y::r ← pop [44] r | none
  guard (fresh [(f.text,3)] x.text && fresh [(f.text,3),(x.text,0)] y.text)
  let env := [(x.text,0),(y.text,1)]
  let r ← op 45 62 (← pop [41] (← pop (word "int") (← pop [58] r)))
  if let some more := pop [40] r then
    let z::r := more | none
    guard (kind.text == word "proc" && fresh ((f.text,3)::env) z.text)
    let brace::r ← pop [41] (← pop (word "int") (← pop [58] r)) | none
    return (⟨(z.text,2)::env,[2],0⟩,true,kind,brace,r)
  let brace::r ← pop (word "int") r | none
  return (⟨env,[],0⟩,false,kind,brace,r)

-- Exact reviewed support text for the empty field schema, with holes
-- only for the fresh private prefix. The test also checks the independent
-- library digest in tools/program_accounting.py.
def validatorParts : List Bytes := [
  word "@(private=\"file\")\n",
  word "pure_validate_4f53cda18c2baa0c_mode::proc \"contextless\"($T:typeid,$Result:",
  word "builtin.bool,$Allow_Owned:",
  word "builtin.bool,$Allow_Refs:",
  word "builtin.bool,$Depth:",
  word "builtin.int,$Site:",
  word "builtin.string,$Mode:",
  word "builtin.int){\nwhen Mode==3 && (",
  word "meta.type_is_slice(T)||",
  word "meta.type_is_dynamic_array(T)||",
  word "meta.type_is_fixed_capacity_dynamic_array(T)||",
  word "meta.type_is_string(T)||",
  word "meta.type_is_pointer(T)||",
  word "meta.type_is_multi_pointer(T)||",
  word "meta.type_is_proc(T)||",
  word "meta.type_is_map(T)||",
  word "meta.type_is_cstring(T)||",
  word "meta.type_is_cstring16(T)||",
  word "meta.type_is_string16(T)||T==",
  word "builtin.rawptr||T==",
  word "builtin.any||T==typeid){#panic(\"Pure code cannot expose reference-containing padded records through value expansion; access named fields directly.\"+Site)} else when Mode!=0 && (",
  word "meta.type_is_pointer(T)||",
  word "meta.type_is_multi_pointer(T)||",
  word "meta.type_is_proc(T)||",
  word "meta.type_is_map(T)||",
  word "meta.type_is_cstring(T)||",
  word "meta.type_is_cstring16(T)||",
  word "meta.type_is_string16(T)||T==",
  word "builtin.rawptr||T==",
  word "builtin.any||T==typeid){#panic((\"Pure code cannot convert values to pointers, procedure values, any or runtime type identities.\" when Mode==1 else \"Pure code cannot observe pointer identities or convert pointers to numeric values.\")+Site)} else when Depth>24{#panic(\"Pure functions do not support recursive reference-containing types or value nesting deeper than 24 levels\"+Site)} else when Allow_Refs && ",
  word "meta.type_is_pointer(T) && T!=",
  word "builtin.rawptr{",
  word "pure_validate_4f53cda18c2baa0c_mode(",
  word "meta.type_elem_type(T),Result,Allow_Owned,Allow_Refs,Depth+1,Site,Mode)} else when Allow_Refs && ",
  word "meta.type_is_fixed_capacity_dynamic_array(T){",
  word "pure_validate_4f53cda18c2baa0c_mode(",
  word "meta.type_elem_type(T),Result,Allow_Owned,Allow_Refs,Depth+1,Site,Mode)} else when Result && ",
  word "meta.type_is_fixed_capacity_dynamic_array(T){",
  word "pure_validate_4f53cda18c2baa0c_mode(",
  word "meta.type_elem_type(T),true,false,false,Depth+1,Site,4)} else when ",
  word "meta.type_is_dynamic_array(T){when Result && !Allow_Owned{#panic(\"Contextless compile-time procedures cannot return dynamic arrays; use fn or a contextful proc\"+Site)}else when Result || Allow_Refs{",
  word "pure_validate_4f53cda18c2baa0c_mode(",
  word "meta.type_elem_type(T),Result,Allow_Owned,Allow_Refs,Depth+1,Site,Mode)}else{",
  word "pure.validate(T,false,Depth,Site)}} else when Mode==0 && ",
  word "meta.type_is_proc(T){} else when ",
  word "meta.type_is_struct(T) && ",
  word "builtin.len(",
  word "builtin.type_of(",
  word "pure.soa_shape(T)))>0{Shape::",
  word "builtin.type_of(",
  word "pure.soa_shape(T));when ",
  word "builtin.len(Shape)>1 && Mode!=0{#panic(\"Pure code cannot expose SOA column addresses.\"+Site)}else when ",
  word "builtin.len(Shape)>1 && Result && !Allow_Owned{#panic(\"SOA slice results require a caller allocator.\"+Site)}else when ",
  word "builtin.len(Shape)==3 && !Result && !Allow_Refs{#panic(\"Pass a slice view of the dynamic SOA to this fn.\"+Site)}else{",
  word "pure_validate_4f53cda18c2baa0c_mode(",
  word "meta.type_elem_type(Shape),Result,Allow_Owned,Allow_Refs,Depth+1,Site,Mode)}} else when ",
  word "meta.type_is_struct(T){",
  word "pure_validate_4f53cda18c2baa0c_mode_record(T,Result,Allow_Owned,Allow_Refs,Depth,Site,Mode)} else when ",
  word "meta.type_is_array(T)||",
  word "meta.type_is_enumerated_array(T)||",
  word "meta.type_is_slice(T){when Result && !Allow_Owned && ",
  word "meta.type_is_slice(T){#panic(\"Contextless compile-time procedures cannot return strings/slices; use fn or a contextful proc\"+Site)}else{",
  word "pure_validate_4f53cda18c2baa0c_mode(",
  word "meta.type_elem_type(T),Result,Allow_Owned,Allow_Refs,Depth+1,Site,Mode)}} else when ",
  word "meta.type_is_union(T){",
  word "pure_validate_4f53cda18c2baa0c_mode_union(T,Result,Allow_Owned,Allow_Refs,Depth,0,Site,Mode)} else{",
  word "pure.validate(T,Result && !Allow_Owned,Depth,Site)}\n}\n@(private=\"file\")\n",
  word "pure_validate_4f53cda18c2baa0c_mode_union::proc \"contextless\"($T:typeid,$Result:",
  word "builtin.bool,$Allow_Owned:",
  word "builtin.bool,$Allow_Refs:",
  word "builtin.bool,$Depth:",
  word "builtin.int,$Index:",
  word "builtin.int,$Site:",
  word "builtin.string,$Mode:",
  word "builtin.int){when Index<",
  word "meta.type_union_variant_count(T){",
  word "pure_validate_4f53cda18c2baa0c_mode(",
  word "meta.type_variant_type_of(T,Index),Result,Allow_Owned,Allow_Refs,Depth+1,Site,Mode);",
  word "pure_validate_4f53cda18c2baa0c_mode_union(T,Result,Allow_Owned,Allow_Refs,Depth,Index+1,Site,Mode)}}\n\n@(private=\"file\")\n",
  word "pure_validate_4f53cda18c2baa0c_mode_record::proc \"contextless\"($T:typeid,$Result:",
  word "builtin.bool,$Allow_Owned:",
  word "builtin.bool,$Allow_Refs:",
  word "builtin.bool,$Depth:",
  word "builtin.int,$Site:",
  word "builtin.string,$Mode:",
  word "builtin.int){\nwhen ",
  word "meta.type_struct_field_count(T)!=(0){\n",
  word "pure_validate_4f53cda18c2baa0c_modepadding_types::struct{value:(",
  word "builtin.type_of(",
  word "builtin.compress_values(",
  word "builtin.expand_values(T{}))) when ",
  word "meta.type_struct_field_count(T)>0 else struct{})}\n",
  word "pure_validate_4f53cda18c2baa0c_modepadding_type_0::struct{value:((",
  word "meta.type_field_type(",
  word "pure_validate_4f53cda18c2baa0c_modepadding_types,\"value\") when ",
  word "meta.type_struct_field_count(T)==1 else (",
  word "meta.type_elem_type(",
  word "meta.type_field_type(",
  word "pure_validate_4f53cda18c2baa0c_modepadding_types,\"value\")) when ",
  word "meta.type_is_array(",
  word "meta.type_field_type(",
  word "pure_validate_4f53cda18c2baa0c_modepadding_types,\"value\")) else ",
  word "meta.type_field_type(",
  word "meta.type_field_type(",
  word "pure_validate_4f53cda18c2baa0c_modepadding_types,\"value\"),\"v0\"))) when ",
  word "meta.type_struct_field_count(T)>0 else struct{})}\n",
  word "pure_validate_4f53cda18c2baa0c_modepadding_type_0_base::struct{value:(",
  word "meta.type_elem_type(",
  word "meta.type_field_type(",
  word "pure_validate_4f53cda18c2baa0c_modepadding_type_0,\"value\")) when ",
  word "meta.type_field_type(",
  word "pure_validate_4f53cda18c2baa0c_modepadding_type_0,\"value\")!=",
  word "builtin.rawptr && ",
  word "meta.type_is_pointer(",
  word "meta.type_field_type(",
  word "pure_validate_4f53cda18c2baa0c_modepadding_type_0,\"value\")) else ",
  word "meta.type_field_type(",
  word "pure_validate_4f53cda18c2baa0c_modepadding_type_0,\"value\"))}\n",
  word "pure_validate_4f53cda18c2baa0c_modepadding_type_0_using::struct{value:(",
  word "meta.type_field_type(",
  word "pure_validate_4f53cda18c2baa0c_modepadding_type_0,\"value\") when ",
  word "meta.type_is_struct(",
  word "meta.type_field_type(",
  word "pure_validate_4f53cda18c2baa0c_modepadding_type_0_base,\"value\")) || ",
  word "meta.type_is_bit_field(",
  word "meta.type_field_type(",
  word "pure_validate_4f53cda18c2baa0c_modepadding_type_0_base,\"value\")) || (",
  word "builtin.len(",
  word "meta.type_field_type(",
  word "pure_validate_4f53cda18c2baa0c_modepadding_type_0_base,\"value\"))<=4 when ",
  word "meta.type_is_array(",
  word "meta.type_field_type(",
  word "pure_validate_4f53cda18c2baa0c_modepadding_type_0_base,\"value\")) else false) else struct{})}\n",
  word "pure_validate_4f53cda18c2baa0c_modepadding_count::(1 when (",
  word "meta.type_base_type(T)==struct #align(",
  word "builtin.align_of(T)){using _:",
  word "meta.type_field_type(",
  word "pure_validate_4f53cda18c2baa0c_modepadding_type_0_using,\"value\") } when ",
  word "meta.type_struct_field_count(T)==1 else false) else 0)\nwhen ",
  word "meta.type_struct_field_count(T)!=(0)+",
  word "pure_validate_4f53cda18c2baa0c_modepadding_count{#panic(\"Pure record fields could not be fully resolved\"+Site)}when Mode!=0 && ",
  word "meta.type_struct_field_count(T)>0{",
  word "pure_validate_4f53cda18c2baa0c_mode(",
  word "meta.type_field_type(",
  word "pure_validate_4f53cda18c2baa0c_modepadding_type_0,\"value\"),Result,Allow_Owned,Allow_Refs,Depth+1,Site,Mode)}\n}\nwhen 0>1{#panic(\"Raw-union storage cannot be proved pure: overlapping fields in a raw-union\"+Site)}else{\n}\n}\n\n@(private=\"file\")\n",
  word "pure_validate_4f53cda18c2baa0c::proc \"contextless\"($T:typeid,$Result:",
  word "builtin.bool,$Allow_Owned:",
  word "builtin.bool,$Allow_Refs:",
  word "builtin.bool,$Depth:",
  word "builtin.int,$Site:",
  word "builtin.string){",
  word "pure_validate_4f53cda18c2baa0c_mode(T,Result,Allow_Owned,Allow_Refs,Depth,Site,0)}"]

def validator (pre : Bytes) := List.intercalate pre validatorParts

def guards (p x y : Bytes) :=
  let check := [10] ++ p ++ word "pure_validate_4f53cda18c2baa0c("
  let param := fun name => check ++ word "type_of(" ++ name ++ word "),false,true,false,0,\" [" ++
    p ++ word "pure_type_site_3_9]\")\n"
  param x ++ param y ++ check ++ word "int,true,true,false,0,\" [" ++
    p ++ word "pure_type_site_3_12]\")\n"

def scratch (p : Bytes) (id : Nat) :=
  let tmp := p ++ word "pure_scratch_" ++ decimal id
  let lib := p ++ word "pure."
  [10] ++ tmp ++ [58] ++ lib ++ word "Scratch\n" ++ lib ++ word "scratch_init(&" ++ tmp ++
    word ")\ndefer " ++ lib ++ word "scratch_destroy(&" ++ tmp ++ word ")\ncontext.allocator=" ++
    lib ++ word "scratch_allocator(&" ++ tmp ++ word ")\ncontext.temp_allocator=context.allocator\n"

def trailer (pre : Bytes) (out : Output) (fn : Bool) : Bytes :=
  let helper := if out.numeric || out.extrema then
    word "\n@(private=\"file\")\n" ++ pre ++
    word "default_value :: proc \"contextless\" (value: $T) -> T { return value }\n"
    else []
  let link := fun on text => if on then word "\nimport " ++ pre ++ word text ++ [10] else []
  (if fn then [10] ++ validator pre ++ [10] else []) ++ helper ++
    link (fn || out.intrinsics) "meta \"base:intrinsics\"" ++
    link fn "builtin \"base:builtin\"" ++
    link out.numeric "numeric \"__thor_runtime:numeric\"" ++
    link out.extrema "sequence \"__thor_runtime:sequence\"" ++
    link fn "pure \"__thor_runtime:pure\""

structure Unit where
  statement : Block
  mode : Delivery
  expected : Bytes

def read (src salt : Bytes) : Option Unit := do
  guard (salt.length == 12 && salt.all (fun c => digit c || (97 ≤ c && c ≤ 102)))
  guard (src.all (fun c => c != 47 && c != 35 && c != 13))
  let ts ← scan src 0 [] []
  guard (!(ts.any fun t => (word "__thor_").isPrefixOf t.text))
  let (s,named,kind,brace,r) ← header ts
  let fn := kind.text == word "fn"
  guard (brace.text == [123])
  let pre := word "__thor_" ++ salt ++ [95]
  let b ← suite ⟨src,pre,named,fn,rangeSites r⟩ (r.length+1) s r
  guard b.returns
  let r ← op 58 58 (← pop (word "main") (← pop [59] b.rest))
  let r ← pop [41] (← pop [40] (← pop (word "proc") r))
  let r ← pop [125] (← pop [123] r)
  guard (r.isEmpty || pop [59] r == some [])
  let pos := brace.pos+1
  let edits ← (do
    if fn then
      let [(x,_),(y,_)] := s.names | none
      guard (!b.out.intrinsics && !b.out.extrema &&
        !ts.any (fun t => t.text == word "defer" || t.text == word "for"))
      let extras := if ts.any (·.text == word "switch") then scratch pre kind.pos else []
      let before := guards pre x y ++ extras ++ b.out.helper
      return [Edit.mk kind.pos (kind.pos+2) (word "proc"), ⟨pos,pos,before⟩]
    return [Edit.mk pos pos b.out.helper])
  let text ← applyEdits src 0 (edits ++ b.out.edits)
  let mode := if named then Delivery.named [2] false else Delivery.direct 1
  let body := if named then Block.chain (.write [.localRef 2] (.literal [0])) b.stmt else b.stmt
  return ⟨body,mode,text ++ trailer pre b.out fn⟩

def accepts (src dst salt : Bytes) :=
  match read src salt with
  | none => false
  | some u => decide (u.expected = dst)

theorem checked {src dst salt : Bytes} (h : accepts src dst salt = true) :
    ∃ u, read src salt = some u ∧ u.expected = dst ∧
      ∀ c, Equivalent u.mode (source c u.mode u.statement) (target c u.mode u.statement) := by
  unfold accepts at h
  split at h
  · contradiction
  · rename_i u heq
    exact ⟨u,heq,of_decide_eq_true h,fun c => simulation c _ _⟩

-- A structured package is closed and has exactly one active Thor file.
-- The directory and output names are checked as well as both contents.
def packageCheck (c : ThorPackage.Config) (fs : List ThorPackage.File)
    (out : List ThorPackage.Output) (hints : List ThorPackage.Hint)
    (obs : List (Bytes × Bytes)) : Bool :=
  match fs,out,hints,obs with
  | [f],[o],[h],[] =>
      f.dir.isEmpty && !f.native && f.selected &&
      ThorPackage.classify c f == some (true,0) && f.dst == o.path && accepts f.raw o.raw h
  | _,_,_,_ => false

theorem package_checked {c f o h}
    (ok : packageCheck c [f] [o] [h] [] = true) :
    f.dir = [] ∧ f.native = false ∧ f.selected = true ∧
    ThorPackage.classify c f = some (true,0) ∧ f.dst = o.path ∧
    ∃ u, read f.raw h = some u ∧ u.expected = o.raw ∧
      ∀ ctx, Equivalent u.mode (source ctx u.mode u.statement) (target ctx u.mode u.statement) := by
  simp [packageCheck] at ok
  exact ⟨ok.1.1.1.1.1,ok.1.1.1.1.2,ok.1.1.1.2,ok.1.1.2,ok.1.2,checked ok.2⟩

end ThorStructured
