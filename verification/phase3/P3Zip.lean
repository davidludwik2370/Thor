import P3ServiceCalls

/- A named zip is one lexical length slot and one borrowed header per
   argument. Column slots are keyed by the labels *at the constructor*,
   not by a use of the label or the name of the original slice. -/
namespace Production.Standard.Calls.Zip
open PartC
set_option autoImplicit false

abbrev Fields := List (String × Site)

structure Column where
  name : String
  site : Site
  value : List Step
  locks : List Site

def Column.key (c : Column) := (c.name,c.site)
def Column.capture (c : Column) : List Step :=
  c.value ++ [.view c.site,.bind c.site c.site]

def captureAll (binder : Site) (cols : List Column) : List Step :=
  cols.flatMap Column.capture ++
  cols.flatMap (fun col => [Step.read col.site col.site, .measure]) ++
  [.reduce .minimum cols.length [], .bind binder binder]

def actuals (c : Check) (terms : List Node) : Option (List (List Node)) := do
  let (q,args) ← match terms with
    | [name,g] => do
      guard (name.text == "zip")
      pure (none,g)
    | [pkg,dot,name,g] => do
      guard (pkg.id && dot.text == "." && name.text == "zip")
      pure (some pkg.text,g)
    | _ => none
  guard (args.text == "(" && Service.visible c .basic q "zip")
  let inputs := arguments args.body
  guard (!inputs.isEmpty)
  return inputs

-- Limit the reader to local integer slice names and their direct
-- subviews. No other input may be evaluated speculatively or twice.
def column (c : Check) (masks : List (Site × List Site))
    (read : List Node → Option Expr) (xs : List Node) : Option Column := do
  let key::eq::base::rest := xs | none
  guard (key.id && key.text != "_" && eq.text == "=" && base.id)
  let v ← c.locals.lookup base.text
  guard (v.ty == .slice && v.member.isNone)
  let locks ← masks.lookup v.atName
  match rest with
  | [] => pure ()
  | [sub] => guard (sub.text == "[")
  | _ => none
  let e ← read (base::rest)
  guard (e.ty == some .slice)
  return ⟨key.text,key.site,e.code,locks⟩

def inputs (c : Check) (masks : List (Site × List Site))
    (read : List Node → Option Expr) (args : List (List Node)) : Option (List Column) := do
  let cols ← args.mapM (column c masks read)
  guard (!cols.isEmpty && (cols.map Column.name).Nodup && (cols.map Column.site).Nodup)
  return cols

def localView (c : Check) (root : Node) : Option (Site × Fields) := do
  let v ← c.locals.lookup root.text
  let .zipped fields := v.ty | none
  return (v.atName,fields)

def length (c : Check) (args : List Node) : Option Expr := do
  let [root] := args | none
  let (slot,_) ← localView c root
  return ⟨some .int,[.read root.site slot],false⟩

-- Column selectors give multipointers, not ordinary slices. Both
-- projection orders check the *row* extent. Only the selected column
-- contributes a load or a store, and its permission stays independent.
def select (p binder slot : Site) (index : List Step) : List Step :=
  [.read p slot,.read p binder,.pick p (.range false true) ⟨true,none⟩] ++
    index ++ [.pick p .item ⟨true,none⟩]

def address (c : Check) (read : List Node → Option Expr)
    (p : Site) (xs : List Node) : Option (List Step) := do
  let [root,a,b,d] := xs | none
  let (binder,fields) ← localView c root
  let (key,idx) ← if a.text == "." && d.text == "[" then some (b,d)
    else if a.text == "[" && b.text == "." then some (d,a) else none
  let slot ← fields.lookup key.text
  guard (key.id && !(c.endpoint idx.body).any (· < 0))
  return select p binder slot (← argumentIndex read idx.body)

end Production.Standard.Calls.Zip
