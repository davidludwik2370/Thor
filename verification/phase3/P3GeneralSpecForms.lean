import P3GeneralSpecSelection
import P3GeneralMixedRule

/- Common abstract syntax boundary. The trees carry original sites and
   typed operands, not parser packets. The labels below distinguish
   declaration obligations, call components, expressions, control and
   storage operations. The principal equations further constrain each
   node's operands, observations and lexical environment. -/
namespace Production.Standard.General.Spec.Forms
open PartC Source Contexts
set_option autoImplicit false

-- A family says which operand conventions apply, not what value a
-- construct returns. In particular, a type-only occurrence is retained
-- but has no ordinary run-time operand evaluation.
inductive Family where
  | native | file | declaration | name | policy | contract
  | operator | collection | array | membership | access | ownership
  | bind | assignment | flow | result | transfer | arm | optional
  | invoke | query | service | format | stage | iteration
  deriving DecidableEq

def family : Mixed.Owner → Option Family
  | .inherited _ => some .native
  | .subscript .. => some .access
  | .extension id => match id with
    | "program-selection" | "program-migration" | "program-odin" => some .file
    | "names-import" | "basic-import" | "names-scope" | "fn-specialize" |
      "fn-input" | "fn-result" | "fn-named" | "binding-slice" => some .declaration
    | "names-using" | "names-location" => some .name
    | "attr-unused" | "attr-ignore" | "attr-no-alloc" | "tool-errors" => some .policy
    | "contract-check" | "contract-consume" | "contract-drain" | "contract-exclusive" |
      "contract-guard" | "contract-owns" | "contract-read" | "contract-return-owned" |
      "contract-return-view" | "contract-shared" | "contract-take" | "contract-worker" |
      "contract-write" => some .contract
    | "expr-struct" | "expr-power" | "expr-repeat" | "expr-concat" |
      "number-big" | "expr-interval" => some .operator
    | "expr-extrema" | "collection-build" | "collection-set" => some .collection
    | "expr-array" => some .array
    | "expr-membership" => some .membership
    | "storage-access" => some .access
    | "storage-generation" | "storage-clean" => some .ownership
    | "binding-immutable" | "scope-owner" => some .bind
    | "emit-assignment" => some .assignment
    | "eval-choice" | "eval-defer" | "eval-order" | "eval-trap" |
      "expr-ternary" | "switch-compare" => some .flow
    | "switch-result" => some .result
    | "eval-exit" | "fn-tail" => some .transfer
    | "switch-skip" => some .arm
    | "optional-panic" | "optional-return" | "optional-list" => some .optional
    | "fn-callback" | "call-default" | "call-site" => some .invoke
    | "call-type" | "call-query" | "expr-constraint" => some .query
    | "basic-map" | "basic-pmap" | "basic-sort" | "basic-zip" | "basic-reduce" |
      "basic-arena" | "basic-clone" | "basic-hash" => some .service
    | "format-fields" | "format-helpers" | "format-life" => some .format
    | "phase-run" | "phase-switch" | "phase-policy" => some .stage
    | "loop-typed" => some .iteration
    | _ => none

-- Check both exceptional routes: indices cannot be treated as plain
-- extensions, and report/cache/emitter obligations have no expression.
#guard ruleIds.all fun id =>
  (family (.extension id)).isSome ==
    !(Mixed.outside.contains id || ["index-view","index-sequence"].contains id)

-- Fixed by the active declaration, after file selection, with the
-- original dialect retained. Specialization cannot change the file.
structure SiteContext where
  dialect : String → Option Dialect.Source
  instances : List Callee
  command : Argv.Command

def origin (env : SiteContext) (path : List Nat) (p : Site) (r : Rule) :
    Option (Occurrence × Family) := do
  let mode ← env.dialect p.1
  guard (p.2.1 ≤ p.2.2)
  let o : Occurrence := ⟨p,mode,r,env.instances,path⟩
  return (o,← family (← Mixed.route env.command o))

-- Grouping is part of the principal form. A new grouping must specify
-- its own operand context. Ordinary scalar and statement children
-- may not propagate a whole-assignment permission.
def admits (r : Rule) (f : Family) : Pattern → Bool
  | .statements | .each _ | .expand _ => true
  | .active => r == .extension "phase-switch"
  | .parentheses => r == .inheritOdin .operation
  | .literalArray => f == .array
  | .member _ => f == .membership
  | .initialize _ => f == .bind || f == .native
  | .assigning _ => f == .assignment
  | .returning .. => f == .transfer
  | .written .. => [.invoke,.service,.format,.query,.stage,.native].contains f
  | .yielded _ => f == .result
  | .unwrap _ _ .panic => r == .extension "optional-panic"
  | .unwrap _ _ .propagate => r == .extension "optional-return"
  | .unwrap .. => r == .extension "optional-list"

-- No implicit argument, store or default can be counted twice by
-- splitting the consuming form into independently typed fragments.
def grouped (r : Rule) (f : Family) (gs : List Grouping) :=
  gs.all (fun g => admits r f g.pattern) &&
    match f,gs.map Grouping.pattern with
    | .array,[.literalArray] | .membership,[.member _] | .bind,[.initialize _,.statements]
    | .assignment,[.assigning _] | .optional,[.unwrap ..] => true
    | .assignment,[.each [.place false true,.value _ false]] => true
    | .array,_ | .membership,_ | .bind,_ | .assignment,_ | .optional,_ => false
    | _,_ => true

-- A conversion or load is identified by its producer, result ordinal
-- and step within that result. No new source span or duplicated child.
structure ImplicitAt where
  producer : Occurrence
  slot : Nat
  stage : Nat
  action : Implicit

def implicitAt (o : Occurrence) (p : Port) :=
  p.delivered.zipIdx.flatMap fun (e,i) =>
    e.steps.zipIdx.map fun (s,j) => ImplicitAt.mk o i j s

-- K is syntax payload (binder, operator, clause, original invocation,
-- etc.). Both judgments consume *one* tree. The payload cannot replace
-- the operand groups, fabricate a conversion or change the occurrence.
structure Tag (K : Type) where
  atUse : Occurrence
  form : Family
  syntaxData : K

abbrev Syntax (K : Type) := Contexts.Tree (Tag K)
variable {K : Type}

inductive Placed (env : SiteContext) : List Nat → Syntax K → Prop where
  | node {path : List Nat} {tag : Tag K} {p : Port} {gs : List Grouping}
      {xs : List (Syntax K)} :
      origin env path tag.atUse.atSource tag.atUse.rule = some (tag.atUse,tag.form) →
      grouped tag.atUse.rule tag.form gs →
      (∀ i (ok : i < xs.length), Placed env (i::path) xs[i]) →
      Placed env path (.node tag p gs xs)

def formed (n : Native) (env : SiteContext) (ctx : Expected) (tree : Syntax K) :=
  Placed env [] tree ∧ Fits n ctx tree

end Production.Standard.General.Spec.Forms
