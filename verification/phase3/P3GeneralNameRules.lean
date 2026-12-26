import P3GeneralFileRules
import P3GeneralTree

namespace Production.Standard.General.Source.NameRules
open PartC Reference.Surface Sequence.Fold
set_option autoImplicit false

-- Inner blocks first. The occurrence fixes the file even for a delayed
-- use or a callee whose caller happens to have a same-spelled import.
structure Use where
  blocks : List Catalog.Block
  root : String
  selector : Option String

def locate (p : Catalog.Project) (a : Catalog.Answers) (atUse : Site) (x : Use) :
    Option Origin.NameAt :=
  Catalog.locate p a ⟨atUse,x.root,x.selector,x.blocks⟩

-- A transparent alias gets its defining cursor, never the user's.
-- Instantiate this relation once per enclosing static substitution.
-- An unresolvable alias cannot silently turn into an ordinary declaration.
inductive Declaration where
  | alias (rhs : Use)
  | declaration
  | storage

def definitions (p : Catalog.Project) (a : Catalog.Answers) (decl : Site → Declaration)
    (env : Origin.Environment) : Prop :=
  Catalog.Complete p a env ∧ ∀ d, match decl d with
    | .alias x => ∃ y, locate p a d x = some y ∧ env.definition d = .alias y
    | .declaration => env.definition d = .declaration
    | .storage => env.definition d = .storage

variable {p : Catalog.Project} {a : Catalog.Answers} {env : Origin.Environment}
  {decl : Site → Declaration} {site : Site} {x : Use}

def selects (p : Catalog.Project) (a : Catalog.Answers) (env : Origin.Environment)
    (site : Site) (x : Use) (b : Origin.Binding) :=
  ∃ y, locate p a site x = some y ∧ Origin.Denotes env y b

theorem unique {b c} (l : selects p a env site x b) (r : selects p a env site x c) : b = c := by
  obtain ⟨_,read,found⟩ := l
  obtain ⟨_,other,resolved⟩ := r
  cases Option.some.inj (read.symm.trans other)
  exact Origin.unique found resolved

-- At a call through a declaration name the written cursor and its
-- environment determine the group. Stored callback values have their
-- own entry rule and cannot use this one.
def named (p : Catalog.Project) (a : Catalog.Answers) (env : Origin.Environment)
    (site : Site) (x : Use) (target : Option Choices.Target) (d : Names.Entry) :=
  ∃ (y : Origin.NameAt) (lookup : Origin.Denotes env y (.original d))
    (known : env.definition d.site = .declaration),
    locate p a site x = some y ∧ target = some (.named env y d lookup known)

theorem namedUnique {t u d e} (l : named p a env site x t d) (r : named p a env site x u e) :
    d = e ∧ t = u := by
  obtain ⟨y,found,_,read,rfl⟩ := l
  obtain ⟨z,other,_,there,rfl⟩ := r
  cases Option.some.inj (read.symm.trans there)
  cases Origin.unique found other
  exact ⟨rfl,rfl⟩

theorem winner {c h d} {r : Request} (atCall : named p a env r.atUse x r.target d)
    (selected : signatureAt c r = some h) :
    selects p a env r.atUse x (.original d) ∧
      ∃ m ∈ Choices.visible d, Choices.accepts h.key m := by
  obtain ⟨y,lookup,_,read,target⟩ := atCall
  obtain ⟨_,_,hit,member⟩ := visibleAt selected
  cases Option.some.inj (hit.symm.trans target)
  exact ⟨⟨_,read,lookup⟩,member⟩

theorem alias {d : Names.Entry} {y : Origin.NameAt} {b}
    (ok : definitions p a decl env) (rhs : decl d.site = .alias x)
    (first : Origin.lookup env y = some (.original d)) :
    Origin.Denotes env y b ↔ selects p a env d.site x b := by
  have link := ok.2 d.site
  rw [rhs] at link
  obtain ⟨z,found,now⟩ := link
  have next : Origin.redirect env (.original d) = some z := by simp [Origin.redirect,now]
  constructor
  · intro h
    cases h with
    | terminal read done =>
      cases Option.some.inj (first.symm.trans read)
      rw [next] at done
      contradiction
    | follow read step tail =>
      cases Option.some.inj (first.symm.trans read)
      cases Option.some.inj (next.symm.trans step)
      exact ⟨_,found,tail⟩
  · rintro ⟨_,other,tail⟩
    cases Option.some.inj (found.symm.trans other)
    exact .follow first next tail

-- Lookup of a stored name yields its location. Reading or writing that
-- location is a separate operation. Its type and permissions are fixed
-- by the declaration under its owning substitution. A reference from an
-- inner activation does not specialize a shared package global anew.
variable {α : Type}

structure Cell where
  key : Callee
  type : Ground
  addressable : Bool
  writable : Bool

def access (cell : Cell) (value : α) : Fragment α :=
  ⟨separate [] [cell.type],fun _ => Control.values [value]⟩

def stored (p : Catalog.Project) (a : Catalog.Answers) (env : Origin.Environment)
    (site : Site) (x : Use) (cell : Cell) (slots : Resolved.Env α)
    (inputs : List Wiring.Pack) (outputs : Wiring.Pack) (f : Fragment α) : Prop :=
  (∃ d, selects p a env site x (.original d) ∧ env.definition d.site = .storage ∧
    cell.key.1 = d.site) ∧ inputs = [] ∧
    outputs = [(cell.type,.place cell.addressable cell.writable)] ∧
    ∃ v, Resolved.read slots cell.key = some v ∧ identical (access cell v) f

theorem current {cell slots ins outs} {f : Fragment α}
    (ok : stored p a env site x cell slots ins outs f)
    {op : Type} (o : Resolved.Operations α op) :
    f.operation [] = Resolved.eval o slots (.name cell.key) := by
  obtain ⟨_,_,_,v,read,same⟩ := ok
  rw [← same.2, Resolved.eval,read]
  rfl

-- Erasing roles for the operational signature alone cannot distinguish
-- int from a writable int place. Require the constructor's source clause
-- on *both* sides of every edge, before erasing the roles. This is an
-- intersection of judgments, not permission to infer a clause from code.
abbrev Clause (α : Type) := Occurrence → List Wiring.Pack → Wiring.Pack → Fragment α → Prop

inductive CheckedForm (s : Rules α) (rule : Clause α) : Wiring.Form → Node α → Prop where
  | node {atUse f out} (edges : List (Wiring.Form × Node α)) :
    rule atUse (edges.map (fun e => Wiring.output e.1)) out f →
    respects s.compatible s.odin s.thor atUse f →
    f.signature ((edges.map (fun e => Wiring.output e.1)).map Wiring.types) (Wiring.types out) →
    (∀ e ∈ edges, CheckedForm s rule e.1 e.2) →
    CheckedForm s rule (.atUse atUse (edges.map (fun e => Wiring.output e.1)) out (edges.map Prod.fst)) (.apply atUse f (edges.map Prod.snd))

variable {s : Rules α} {rule : Clause α} {form : Wiring.Form} {tree : Node α}

theorem connects (ok : CheckedForm s rule form tree) : Wiring.Connects s form tree := by
  induction ok with
  | node es _ link sig _ ih => exact .node es link rfl sig ih

theorem prescribed {o ins outs xs op ys}
    (ok : CheckedForm s rule (.atUse o ins outs xs) (.apply o op ys)) :
    rule o ins outs op := by
  cases ok with | node _ source _ _ _ => exact source

theorem commands {defs : Package.Declarations α} {rules : Package.Dictionary α}
    {forms : Callee → Option Wiring.Form} {laws : Package.Activation α → Clause α}
    (keep : ∀ k, (defs k).isSome = (forms k).isSome)
    (head : ∀ k d t, defs k = some d → forms k = some t →
        d.head.key = k ∧ Wiring.output t = d.head.signature.results.map (fun u => (u,Wiring.Role.value)))
    (all : ∀ a d t n, defs a.key = some d → forms a.key = some t →
        Package.matched d a = some n → CheckedForm (rules a) (laws a) t n) :
    Package.Covered defs rules :=
  Wiring.covered (forms := forms) ⟨keep,head,fun _ _ _ _ h g m => connects (all _ _ _ _ h g m)⟩

end Production.Standard.General.Source.NameRules


