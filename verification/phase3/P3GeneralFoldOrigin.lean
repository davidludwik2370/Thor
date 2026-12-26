import P3GeneralImportScope
import P3GeneralFoldActive

namespace Production.Standard.General.Source.Sequence.Fold.Origin
open PartC Reference.Surface
set_option autoImplicit false

-- A reference uses the lexical frame at its own occurrence. In
-- particular a constant initializer keeps its own file's imports.
structure NameAt where
  scope : Names.Frame
  root : String
  selector : Option String

inductive Binding where
  | builtin (name : String)
  | original (decl : Names.Entry)
  deriving DecidableEq

-- Only transparent source constants can redirect name resolution.
-- A stored callback, parameter or return slot always denotes itself.
inductive Definition where
  | alias (rhs : NameAt)
  | declaration
  | storage

structure Environment where
  context : Packages.Context
  modules : Opened.Modules
  definition : Site → Definition

def lookup (env : Environment) (x : NameAt) : Option Binding :=
  match x.scope.lookup x.root with
  | none => if x.selector.isNone then some (.builtin x.root) else none
  | some _ => Binding.original <$> Opened.resolve env.modules x.scope x.root x.selector

def redirect (env : Environment) : Binding → Option NameAt
  | .builtin _ => none
  | .original d => match env.definition d.site with
    | .alias x => some x
    | _ => none

-- Least relation. Arbitrarily long chains are permitted, but cycles
-- cannot establish an identity. An absent builtin is rejected by
-- the native table below. Failure never retries by bare spelling.
inductive Denotes (env : Environment) : NameAt → Binding → Prop where
  | terminal {x a} : lookup env x = some a → redirect env a = none → Denotes env x a
  | follow {x a y b} : lookup env x = some a → redirect env a = some y →
      Denotes env y b → Denotes env x b

theorem unique {env x a b} (left : Denotes env x a) (right : Denotes env x b) :
    a = b := by
  induction left with
  | terminal h stop =>
    cases right with
    | terminal read _ => exact Option.some.inj (h.symm.trans read)
    | follow read more _ =>
      cases Option.some.inj (h.symm.trans read)
      rw [stop] at more
      contradiction
  | follow h more _ ih =>
    cases right with
    | terminal read stop =>
      cases Option.some.inj (h.symm.trans read)
      rw [stop] at more
      contradiction
    | follow read next rest =>
      cases Option.some.inj (h.symm.trans read)
      cases Option.some.inj (more.symm.trans next)
      exact ih rest

-- Both the package identity and the original declaration participate
-- in the lookup. An overload group is refined by the selected key.
inductive Native where
  | builtin (name : String)
  | installed (path : String) (packageId : Site) (decl : Names.Entry)
  deriving DecidableEq

def classify (env : Environment) : Binding → Option Native
  | .builtin name => some (.builtin name)
  | .original d => do
    let .declaration := env.definition d.site | none
    let m ← Opened.unique env.modules (fun m => m.contents.active.contains d)
    guard (Opened.authorized env.context m.path)
    return .installed m.path m.contents.identity d

theorem owner {env x path pkg d} (bound : classify env x = some (.installed path pkg d)) :
    x = .original d ∧ env.definition d.site = .declaration ∧
    Opened.authorized env.context path ∧
    ∃ m ∈ env.modules, m.path = path ∧ m.contents.identity = pkg ∧ d ∈ m.contents.active := by
  cases x with
  | builtin => simp [classify] at bound
  | original decl =>
    simp only [classify] at bound
    split at bound
    · rename_i eq
      obtain ⟨m,only,found⟩ := Option.bind_eq_some_iff.mp bound
      simp only [guard] at found
      split at found
      · rename_i yes
        cases found
        unfold Opened.unique at only
        split at only
        · rename_i z hit
          cases only
          have mem : m ∈ env.modules.filter (fun mod => mod.contents.active.contains d) := by
            rw [hit]
            exact List.mem_cons_self
          obtain ⟨belongs,active⟩ := List.mem_filter.mp mem
          exact ⟨rfl,eq,yes,m,belongs,rfl,rfl,List.contains_iff_mem.mp active⟩
        · contradiction
      · contradiction
    · contradiction

-- This table is fixed by the language, the selected Odin and its
-- installed libraries. Missing entries require the ordinary definition
-- or opaque-call rule. A user declaration cannot be inserted by name.
structure Vocabulary (α : Type) where
  environment : Environment
  primitive : Native → Callee → Option α

def member (k : Callee) : Native → Prop
  | .builtin _ => True
  | .installed _ _ d => if d.candidates.isEmpty then k.1 = d.site else k ∈ d.candidates

-- Syntax operations (an index, a slot, a #runtime marker, etc.) carry
-- their language meaning directly. For a named call, the selected
-- specialization and binding must be the ones in the native catalogue.
inductive Form (α : Type) where
  | syntaxNode (operation : α)
  | named (word : NameAt) (selected : Callee)

variable {α β : Type}

def Meaning (v : Vocabulary α) : Form α → α → Prop
  | .syntaxNode expected,op => expected = op
  | .named x k,op => ∃ b n, Denotes v.environment x b ∧
      classify v.environment b = some n ∧ member k n ∧ v.primitive n k = some op

theorem single {v : Vocabulary α} {form a b}
    (one : Meaning v form a) (two : Meaning v form b) : a = b := by
  cases form with
  | syntaxNode => exact one.symm.trans two
  | named x k =>
    obtain ⟨_,_,a1,c1,_,table1⟩ := one
    obtain ⟨_,_,a2,c2,_,table2⟩ := two
    cases unique a1 a2
    cases Option.some.inj (c1.symm.trans c2)
    exact Option.some.inj (table1.symm.trans table2)

theorem noFallback {v : Vocabulary α} {x k op b}
    (resolved : Denotes v.environment x b) (unknown : classify v.environment b = none) :
    ¬Meaning v (.named x k) op := by
  rintro ⟨_,_,read,found,_⟩
  cases unique resolved read
  rw [unknown] at found
  contradiction

structure Leaf (v : Vocabulary α) where
  form : Form α
  operation : α
  resolved : Meaning v form operation

def adapt (v : Vocabulary α) (o : Resolved.Operations β α) : Resolved.Operations β (Leaf v) where
  prim site op := o.prim site op.operation
  write := o.write
  truth := o.truth
  target := o.target
  domain := o.domain
  finishRows := o.finishRows
  bindLocal := o.bindLocal

theorem evaluate {v : Vocabulary α} (o : Resolved.Operations β α)
    (op : Leaf v) {expected} (ok : Meaning v op.form expected) (p xs) :
    (adapt v o).prim p op xs = o.prim p expected xs := by
  change o.prim p op.operation xs = _
  rw [single op.resolved ok]

end Production.Standard.General.Source.Sequence.Fold.Origin
