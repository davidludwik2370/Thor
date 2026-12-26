import P3GeneralSourceResults

namespace Production.Standard.General.Source.Raw.Body.Switch
open PartC (Site)
open ThorFrontParse (Tree)
open Production.Standard.General.Choice Resolved.Core Control
set_option autoImplicit false

def subject (c : Context) (bs : Lexical) (t : Tree) : Option Subject := do
  let arg ← if ((header t).wire.roles.lookup "expr").isNone then some none
    else (child t "expr").map some
  subjectAt c.unit (expression c bs) (site c.unit t) arg

def label (c : Context) (env : Lexical) := readLabel c.unit (expression c env)

-- Keep the source order for both default and ordinary arms. Default
-- is a fallback for search but an ordinary successor for fallthrough.
def unpack : List (List Kind) → List (Term Item) → Option (List (Row Item (Term Item)))
  | [],[] => some []
  | [],_::_ => none
  | ks::rest,terms => do
    let (ps,b::more) ← labels ks terms | none
    return (ps,b) :: (← unpack rest more)

theorem count {ks terms result} (ok : unpack ks terms = some result) :
    result.map (fun r => r.1.length) = ks.map List.length := by
  induction ks generalizing terms result with
  | nil => cases terms <;> simp_all [unpack]
  | cons k ks ih =>
    rw [unpack] at ok
    obtain ⟨⟨ps,rest⟩,used,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases rest with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨rows,more,h⟩ := Option.bind_eq_some_iff.mp ok
      cases h
      simp [width used,ih more]

def run (p : Site) (explicitSubject : Bool) (shape : List (List Kind)) (args : List (Term Item)) :=
  let (x,rest) := if explicitSubject then (args.head?,args.drop 1) else (none,args)
  match unpack shape rest with
  | some rows => dispatch (domain p) p x rows id skip
  | none => Resolved.malformed "switch partition"

structure Clause (c : Context) where
  patterns : List Label
  body : Unit → Attempt (Piece c)
  falls : Bool
  breaks : Bool

variable {c : Context}

def labelPieces (c : Context) (s : Subject) (prior : Operand) (ls : List Label) :
    Option (List (Piece c)) := do
  let mut earlier := prior
  let mut out := []
  for l in ls do
    for (p,x) in l.terms do
      let step ← place c p x [(s.ty,.value)]
      out := guarded earlier false step :: out
    earlier := connective s.atUse false earlier l.hit
  return out.reverse

def assemble (c : Context) (t : Tree) (s : Subject) (rows : List (Clause c)) : Attempt (Piece c) := do
  let p := site c.unit t
  let pats := rows.flatMap Clause.patterns
  let defaults := rows.filter (·.patterns.isEmpty)
  guard (defaults.length ≤ 1 && distinct s pats)
  let start ← s.expr.toList.mapM fun x => place c s.atUse x [(s.ty,.value)]
  let mut plans := []
  let mut tests := []
  let mut actions := []
  let mut previous := bit false
  let mut falling := bit false
  for row in rows do
    let labels ← labelPieces c s previous row.patterns
    let here := matchAny p row.patterns
    let selected := matchRow p pats previous row.patterns
    let enter := connective p false falling selected
    plans := (row,labels,enter) :: plans
    tests := tests ++ labels.flatMap Piece.uses
    falling := if row.falls then enter else bit false
    previous := connective p false previous here
  -- All label tests precede the bodies, even for a leading default.
  -- Keep the very same guard for a suspended and a completed read.
  let before := start.flatMap Piece.uses ++ tests
  let mut pieces := []
  let mut stops := !defaults.isEmpty
  for (row,labels,enter) in plans.reverse do
    let part ← preceding (fun _ => before ++ actions) (row.body ()) (some (enter,true))
    let body := guarded enter true part
    pieces := pieces ++ labels ++ [body]
    actions := actions ++ body.uses
    stops := stops && body.stops && !row.breaks && !row.falls
  let shapes := rows.map fun r => r.patterns.map Label.kind
  let extension := pats.any fun l => match l.kind with
    | .compare op => op != .eq
    | _ => false
  let kind := if extension then Source.Rule.extension "switch-compare" else .inheritOdin .branch
  let code ← node c t kind (start ++ pieces) (run p s.expr.isSome shapes) stops
  -- A leading default may depend on a label written later. Schedule
  -- guards in search order before the requests in the selected bodies.
  return {code with uses := before ++ actions}

end Production.Standard.General.Source.Raw.Body.Switch
