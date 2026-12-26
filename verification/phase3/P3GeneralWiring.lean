import P3GeneralPackage

namespace Production.Standard.General.Source.Wiring
open PartC
set_option autoImplicit false

-- The inputs and output of one *resolved* source constructor after
-- context-directed conversions. A read of a place is an operation.
-- A map entry can take an assignment without supporting address-of.
inductive Role where
  | value | constant | typeArg | blank
  | place (addressable writable : Bool)

abbrev Pack := List (Ground × Role)
def types (xs : Pack) := xs.map Prod.fst

-- One node per retained operation, including implicit conversions.
-- Child order is source order, not necessarily execution order.
inductive Form where
  | atUse (source : Occurrence) (inputs : List Pack) (outputs : Pack) (children : List Form)

def output : Form → Pack
  | .atUse _ _ ys _ => ys

variable {α : Type} {s : Rules α}
-- No flattening the operand packs, substituting a similar site or
-- silently loading a place at an inherited/extended boundary.
inductive Connects (s : Rules α) : Form → Node α → Prop where
  | node {site f ins outs} (edges : List (Form × Node α)) :
    respects s.compatible s.odin s.thor site f →
    ins = edges.map (fun e => output e.1) →
    f.signature (ins.map types) (types outs) →
    (∀ e ∈ edges, Connects s e.1 e.2) →
    Connects s (.atUse site ins outs (edges.map Prod.fst)) (.apply site f (edges.map Prod.snd))

private theorem packs (edges : List (Form × Node α))
    (all : ∀ e ∈ edges, Ready s e.2 (types (output e.1))) :
    Types (edges.map Prod.snd) ((edges.map fun e => output e.1).map types) := by
  induction edges with
  | nil => exact .nil
  | cons e more ih =>
    exact .cons (all e (by simp)).2 (ih fun x mem => all x (by simp [mem]))

theorem ready {form : Form} {tree : Node α} (ok : Connects s form tree) :
    Ready s tree (types (output form)) := by
  induction ok with
  | node edges localRule matchPorts accepted _ ih =>
    subst_vars
    constructor
    · apply Checked.node localRule
      intro child mem
      obtain ⟨e,inside,rfl⟩ := List.mem_map.mp mem
      exact (ih e inside).1
    · exact .formed (packs edges ih) accepted

-- Source order and number of occurrences are fixed independently of
-- whether a control operator happens to run an operand.
inductive Syntax where
  | node (atUse : Occurrence) (children : List Syntax)

def sites : Form → Syntax
  | .atUse p _ _ children => .node p (children.map sites)

def observed : Node α → Syntax
  | .apply p _ children => .node p (children.map observed)

theorem original {form : Form} {tree : Node α} (ok : Connects s form tree) :
    observed tree = sites form := by
  induction ok with
  | node edges _ _ _ _ ih =>
    simp only [observed,sites,List.map_map]
    exact congrArg _ (List.map_congr_left fun e mem => ih e mem)

theorem matched {site args result children} {tree : Node α}
    (ok : Connects s (.atUse site args result children) tree) : args = children.map output := by
  cases ok with
  | node edges _ same _ _ => simpa only [List.map_map,Function.comp_def] using same

-- Reconstruct the term using only the ordered source occurrences
-- and the selected local rules. No executable fragments from the
-- proposed composition are needed here.
def assemble (s : Rules α) : Syntax → Option (Control.Term α)
  | .node site children =>
    if admissible site then
      (if native site s.compatible then s.odin site else s.thor site).bind fun f =>
        (children.mapM (assemble s)).map f.operation
    else none

private theorem rebuild (tree : Node α) (s : Rules α) :
    assemble s (observed tree) = expected s.compatible s.odin s.thor tree := by
  induction tree using Node.rec (motive_2 := fun children =>
    (children.map observed).mapM (assemble s) = children.mapM (expected s.compatible s.odin s.thor)) with
  | apply site f children ih => rw [observed,assemble,expected,ih]
  | nil => rfl
  | cons a as first more => rw [List.map_cons,List.mapM_cons,List.mapM_cons,first,more]

theorem behavior {form : Form} {tree : Node α} (ok : Connects s form tree) :
    assemble s (sites form) = some (evaluate tree) := by
  rw [←original ok,rebuild,composed (ready ok).1]

-- The admissible invocations are supplied by the public interface.
-- The resolved syntax fixes both their domain and their body.
theorem prepared {domain : Context → Prop} {forms : Context → Option Form} {b : Entries α}
    (active : ∀ c, domain c ↔ (forms c).isSome)
    (each : ∀ c, Option.Rel (Connects s) (forms c) (b c)) : Prepared s domain b where
  exactDomain c := by
    rw [active]
    have h := each c
    generalize forms c = a, b c = z at *
    cases h <;> rfl
  all c tree existsAt := by
    have link := each c
    rw [existsAt] at link
    generalize forms c = a at link
    cases link with
    | some connected => exact ⟨_,ready connected⟩

-- Static choices belong to the specialization, never to an invocation
-- serial or a runtime argument. Captures and parameter values still vary.
structure Bodies (defs : Package.Declarations α) (rules : Package.Dictionary α)
    (forms : Callee → Option Form) : Prop where
  retained : ∀ k, (defs k).isSome = (forms k).isSome
  header : ∀ k d form, defs k = some d → forms k = some form →
    d.head.key = k ∧ output form = d.head.signature.results.map (fun t => (t,Role.value))
  uses : ∀ a d form tree, defs a.key = some d → forms a.key = some form →
    Package.matched d a = some tree → Connects (rules a) form tree

variable {defs : Package.Declarations α} {rules : Package.Dictionary α}
  {forms : Callee → Option Form}

theorem covered (ok : Bodies defs rules forms) : Package.Covered defs rules := by
  have existsForm {k d} (h : defs k = some d) : ∃ p, forms k = some p := by
    rw [←Option.isSome_iff_exists,←ok.retained,h]
    rfl
  constructor
  · intro k d h
    obtain ⟨p,hp⟩ := existsForm h
    exact (ok.header k d p h hp).1
  · intro a d tree h matchTree
    obtain ⟨p,hp⟩ := existsForm h
    have done := ready (ok.uses a d p tree h hp matchTree)
    rw [(ok.header _ d p h hp).2] at done
    simpa [types,Function.comp_def] using done

theorem stable (ok : Bodies defs rules forms) {a b : Package.Activation α} {d x y}
    (same : a.key = b.key) (found : defs a.key = some d)
    (first : Package.matched d a = some x) (second : Package.matched d b = some y) :
    observed x = observed y := by
  have present := ok.retained a.key
  rw [found] at present
  obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp present.symm
  exact (original (ok.uses a d p x found hp first)).trans
    (original (ok.uses b d p y (same ▸ found) (same ▸ hp) second)).symm

end Production.Standard.General.Source.Wiring
