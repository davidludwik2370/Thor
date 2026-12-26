import P3Nodes

/- Declaration policy is attached to the source binder before name or
   effect checking. In particular a member of an ignore set is never
   looked up in the environment of the program. -/
namespace Production.Standard.Attributes
open PartC Calls
set_option autoImplicit false

inductive Rule where
  | unused | immutable | pure | semicolon | lifetimeUnknown | leakUnknown
  deriving DecidableEq

def rule : String → Option Rule
  | "unused" => some .unused
  | "immutable" => some .immutable
  | "pure" | "fn" => some .pure
  | "semicolon" => some .semicolon
  | "lifetime_unknown" => some .lifetimeUnknown
  | "leak_unknown" => some .leakUnknown
  | _ => none

structure Policy where
  start : Option Site := none
  unused : Option Site := none
  free : Option Site := none
  ignored : List Rule := []
  ignoreAt : Option Site := none
  problem : Option Cause := none

def Policy.bad (a : Policy) (key : String) (point : Site) : Policy :=
  {a with problem := a.problem <|> some ⟨"check",key,point,[]⟩}

def Policy.muted (a : Policy) (r : Rule) :=
  a.ignored.contains r || (r == .unused && a.unused.isSome)

-- An unresolved effect can be acknowledged at its root. A concrete
-- misuse, leak or mandatory compiler error does not have a mutable rule.
inductive Finding where
  | recommendation (declaration : Site) (rule : Rule)
  | uncertain (roots : List Site) (cleanup : Bool)
  | confirmed (origin : Site)
  | mandatory (cause : Cause)

abbrev Policies := List (Site × Policy)
def muted (ps : Policies) (p : Site) (r : Rule) := (ps.lookup p).any (·.muted r)
def quiet (ps : Policies) : Finding → Bool
  | .recommendation p r => muted ps p r
  | .uncertain roots cleanup => !roots.isEmpty && roots.all fun p =>
    muted ps p (if cleanup then .leakUnknown else .lifetimeUnknown)
  | .confirmed _ | .mandatory _ => false

-- Whole token groups, with an optional final comma. Empty members are
-- left for diagnostic handling and cannot silently drop the next member.
def items (group : Node) :=
  let parts := arguments group.body
  if parts.getLast?.any List.isEmpty then parts.dropLast else parts

def memberRule (a : Policy) (xs : List Node) : Option Policy := do
  let [dot,k] := xs | none
  guard (dot.text == ".")
  let some r := rule k.text | return a.bad "attr-ignore" (span dot.site k.site)
  return {a with ignored := a.ignored.insert r}

def ignoreSet (a : Policy) (group p : Site) (v : Node) : Option Policy := do
  -- Attribute groups attach from the declaration outwards. Within one
  -- group the second ignore entry is the duplicate.
  if let some prev := a.ignoreAt then
    return a.bad "attr-ignore" (if prev.2.1 < group.2.1 then prev else p)
  let a := {a with ignoreAt := some p}
  if v.text == "{" then
    let xs := items v
    if xs.isEmpty then return a.bad "attr-ignore" v.site
    return ← xs.foldlM memberRule a
  -- Quoted legacy comma lists. No escape interpretation is admitted
  -- by this ASCII reader, just like the other quoted package tokens.
  -- Use reducible operations here too. A native string search would
  -- leave the kernel unable to check even a concrete legacy spelling.
  let '"'::tail := v.text.toList | none
  guard (tail.getLast? == some '"')
  let fields := List.splitOn ',' tail.dropLast
  let names ← fields.mapM fun name =>
    let left := name.dropWhile Char.isWhitespace
    rule (String.ofList (left.reverse.dropWhile Char.isWhitespace).reverse)
  return {a with ignored := names.eraseDups}

-- Retain a separate contract group for the existing ownership grammar.
structure Parsed where
  policy : Policy := {}
  contract : List Node := []

def add (atSign form : Node) (a : Parsed) (xs : List Node) : Option Parsed := do
  let k::rest := xs | none
  let p ← region xs
  let pol := {a.policy with start := a.policy.start <|> some atSign.site}
  match k.text with
  | "unused" =>
    if let some prev := pol.unused then
      return {a with policy := pol.bad "attr-unused" (if prev.2.1 < atSign.site.2.1 then p else prev)}
    if !rest.isEmpty then return {a with policy := pol.bad "attr-unused" p}
    return {a with policy := {pol with unused := some k.site}}
  | "no_alloc" =>
    if !rest.isEmpty || pol.free.isSome then return {a with policy := pol.bad "attr-no-alloc" p}
    return {a with policy := {pol with free := some (span atSign.site form.site)}}
  | "vet_ignore" =>
    let [eq,v] := rest | none
    guard (eq.text == "=")
    return {a with policy := ← ignoreSet pol atSign.site p v}
  | "contract" =>
    guard a.contract.isEmpty
    return {a with contract := [atSign,.mk "(" form.site xs]}
  | _ => none

def peel : List Node → Parsed → Option (Parsed × List Node)
  | x::v::rest,a => do
    if x.text != "@" then return (a,x::v::rest)
    let groups := if v.text == "(" then items v else [[v]]
    guard (!groups.isEmpty)
    peel rest (← groups.foldlM (add x v) a)
  | xs,a => some (a,xs)

-- Join consecutive attribute rows before splitting the declaration
-- prefix. This never reattaches across an intervening statement.
def attach : List (List Node) → Option (List (List Node))
  | [] => some []
  | row::tail => do
    if !row.head?.any (·.text == "@") then return row::(← attach tail)
    let (_,body) ← peel row {}
    if !body.isEmpty then return row::(← attach tail)
    let next::rest ← attach tail | none
    guard (!next.isEmpty)
    return (row ++ next)::rest

end Production.Standard.Attributes
