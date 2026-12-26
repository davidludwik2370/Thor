import P3Physical

/- The base grammar already handles standalone openings, fields and
   parameters. A declaration can also carry a leading using modifier.
   Its span, like a Field's, starts at the first binder. Keep every
   original token position and require a binder for each modifier. -/
namespace Production.Frontend.Declarations
open ThorInput (Tokens)
open ThorFrontParse
set_option autoImplicit false

def separate : Tokens → Tokens × List Nat
  | [] => ([],[])
  | t :: more =>
    let (rest,keys) := separate more
    if txt t == "using" && (nameGroup more).isSome then
      match more with
      | n :: _ => (rest,n.pos :: keys)
      | [] => (t :: rest,keys)
    else (t :: rest,keys)

def attach (keys : List Nat) : Tree → Tree × List Nat
  | .node r cs fs info =>
    let children := cs.map (attach keys)
    let below := children.flatMap Prod.snd
    let here := match r.wire.groups.lookup "names" with
      | some (n :: _) => if (r.kind == "Declaration" || r.kind == "Field") && keys.contains n.1
          then [n.1] else []
      | _ => []
    (.node r (children.map Prod.fst) fs {info with promoted := info.promoted || !here.isEmpty},
      here ++ below)

def restore (keys : List Nat) (ds : List Item) : Option (List Item) := do
  let annotated := ds.map (fun d => attach keys d.tree)
  guard (keys.Nodup ∧ (annotated.flatMap Prod.snd).Perm keys)
  return annotated.map fun p => ⟨p.1⟩

theorem accounts {keys ds out} (ok : restore keys ds = some out) :
    keys.Nodup ∧ ((ds.map fun d => attach keys d.tree).flatMap Prod.snd).Perm keys := by
  simp only [restore,guard] at ok
  split at ok
  · assumption
  · contradiction

-- A type can contain a call whose actuals use the ordinary expression
-- grammar, including procedure bodies and a spread. The base type
-- reader has no statement reader and accepts only unspread lists.
-- Preserve the same ellipsis role as the ordinary expression reader.
abbrev Actuals := List ((Nat × Nat) × List Tree × Option ThorIndexRoute.Span)

def hasBody : Tree → Bool
  | .node r xs .. => (r.kind == "Procedure" && (r.wire.roles.lookup "body").isSome)
    || xs.any hasBody

def nestedArgs (ts : Tokens) : Option (List Tree × Option ThorIndexRoute.Span × ThorInput.Token × Tokens) := do
  let (_,rest) ← expect "(" ts
  guard (args (expr (rest.length+1) {}) ")" (rest.length+1) rest).isNone
  let read := exprUsing (literalReader (block (rest.length+1))) (expressionFuel rest) {}
  let (xs,spread,r,after) ← arguments read ")" (rest.length+1) rest
  guard (spread.isSome || xs.any hasBody)
  return (xs,spread,r,after)

def takeCalls : Nat → Tokens → Tokens × Actuals
  | 0,ts => (ts,[])
  | _,[] => ([],[])
  | n+1,t::more =>
    if let some (xs,spread,r,after) := if isName t then nestedArgs more else none then
      let (tail,rows) := takeCalls n after
      (t::more.take 1 ++ r::tail, ((finish t,finish r),xs,spread)::rows)
    else
      let (tail,rows) := takeCalls n more
      (t::tail,rows)

def putCalls (rows : Actuals) : Tree → Tree × List (Nat × Nat)
  | .node r cs fs info =>
    let below := cs.map (putCalls rows)
    let marks := below.flatMap Prod.snd
    let current := Tree.node r (below.map Prod.fst) fs info
    match r.kind,below,r.wire.groups with
    | "Call",[(head,_)],[("args",[])] =>
      let key := (head.span.2,r.span.2)
      match rows.lookup key with
      | some (xs,spread) =>
        let roles := r.wire.roles ++ spread.toList.map fun s => ("ellipsis",s)
        let wire := {r.wire with roles, groups := [("args",xs.map Tree.span)]}
        (.node {r with wire} (head :: xs) fs info,key::marks)
      | none => (current,marks)
    | _,_,_ => (current,marks)

-- A successful parse accounts for each recovered list exactly once.
-- A procedure signature, parenthesized term or attribute cannot absorb it.
def restoreCalls (rows : Actuals) (ds : List Item) : Option (List Item) := do
  let out := ds.map fun d => putCalls rows d.tree
  let keys := rows.map Prod.fst
  guard (keys.Nodup ∧ (out.flatMap Prod.snd).Perm keys)
  return out.map fun entry => ⟨entry.1⟩

theorem listsPreserved {rows ds out} (ok : restoreCalls rows ds = some out) :
    (rows.map Prod.fst).Nodup ∧
    ((ds.map fun d => putCalls rows d.tree).flatMap Prod.snd).Perm (rows.map Prod.fst) := by
  simp only [restoreCalls,guard] at ok
  split at ok
  · assumption
  · contradiction

def withCalls (ts : Tokens) : Option (List Item) := do
  let (reduced,rows) := takeCalls ts.length ts
  guard (!rows.isEmpty)
  restoreCalls rows (← decls reduced.length reduced)

def parse (body : Tokens) : Option (List Item) := do
  if let some ds := decls body.length body then return ds
  let (ts,keys) := separate body
  if keys.isEmpty then return ← withCalls body
  restore keys (← decls ts.length ts <|> withCalls ts)

theorem retained {body : Tokens} {ds} (ok : decls body.length body = some ds) :
    parse body = some ds := by simp [parse,ok]

end Production.Frontend.Declarations
