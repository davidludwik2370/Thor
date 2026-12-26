import P3GeneralContractPorts

namespace Production.Standard.General.Source.Sequence.Fold.Incoming
open PartC Application.Callable Lifetime Contracts Agreement
set_option autoImplicit false

-- The input half of the ordinary contract judgment. In particular,
-- the outcome of a conditional transfer is not available at entry.
def destination (h : Heap) (args : List Agreement.Argument) (dst : Component) :=
  ∃ d ∈ args, d.component = dst ∧ d.path.allocation.mutable ∧
    d.path.current h ∧ d.path.allocation.present h.shared ∧ 0 < d.path.allocation.size ∧
    slots ⟨h,h,[],[],none,args,[]⟩ d ∧ stock h d d.contents ∧
    (dst.shape = .emptySlot → d.contents = [])

def requires (h : Heap) (args : List Agreement.Argument) (x : Agreement.Argument) (d : Contracts.Demand) : Prop :=
  (∀ p ∈ parts x, p.current h ∧ p.allocation.present h.shared) ∧
  (d.clause.kind.linear → disjoint args x ∧ independent (parts x)) ∧
  match d.clause.kind with
  | .read => True
  | .write => ∀ p ∈ parts x, p.allocation.mutable
  | .exclusive => x.path.allocation.mutable ∧ freeOfLoans h.shared x.path.allocation.base
  | .consume => ∀ p ∈ parts x, p.release h
  | .drain => ∀ p ∈ x.rows, p.release h
  | .take => x.path.release h ∧ ∀ dst, d.destination = some dst → destination h args dst
  | _ => False

-- No condition added to the entry domain may exclude a legal call.
theorem necessary {f x d} (ok : requirement f x d) :
    requires f.before f.inputs x d := by
  obtain ⟨here,distinct,_,effects⟩ := ok
  refine ⟨here,distinct,?_⟩
  cases kind : d.clause.kind <;> rw [kind] at effects
  · trivial
  · exact fun p mem => (effects p mem).2
  · exact effects.2
  · exact fun p mem => (effects.1 p mem).1
  · refine ⟨effects.1,?_⟩
    intro dst eq
    have target := effects.2.2
    rw [eq] at target
    obtain ⟨z,mem,same,writable,current,present,pos,ranges,_,owned,_,empty,_⟩ := target
    exact ⟨z,mem,same,writable,current,present,pos,ranges,owned,empty⟩
  · exact effects
  · exact fun p mem => (effects.2 p mem).1
  all_goals exact effects

-- Resolve the annotation on the specialization once. No annotation
-- means no additional separation, release, or ownership requirement.
abbrev Clauses := Option (Contracts.Interface × Annotation)

def projected (h : Header) (xs : List Parts) (x : Agreement.Argument) :=
  ∃ (i : Nat), ∃ formal operand relative, h.inputs[i]? = some formal ∧ xs[i]? = some operand ∧
    formal.binder = x.component.binder ∧ Ports.qualify formal.name relative = x.component.name ∧
    operand.inventory (relative,x.component.shape) = some (x.path,x.rows,x.contents) ∧
    (∀ path ∈ parts x, ∃ a, operand.backing a ∧ a.path = path)

def accepts (initial : Heap) (h : Header) (xs : List Parts) : Clauses → Prop
  | none => True
  | some (api,terms) =>
    ∃ summary, ∃ (args : List Agreement.Argument), Contracts.resolve api terms = some summary ∧
      (args.map Agreement.Argument.component) = api.inputs ∧
      (∀ x ∈ args, projected h xs x) ∧
      ∀ d ∈ summary.demands, ∃ x ∈ args, x.component = d.input ∧ requires initial args x d

theorem before {api terms s f h xs}
    (bound : Contracts.resolve api terms = some s) (ok : Holds s f)
    (ordered : f.inputs.map Agreement.Argument.component = api.inputs)
    (paths : ∀ x ∈ f.inputs, projected h xs x) :
    accepts f.before h xs (some (api,terms)) := by
  refine ⟨s,f.inputs,bound,ordered,paths,?_⟩
  intro d mem
  obtain ⟨x,found,component,checked⟩ := ok.inputs d mem
  exact ⟨x,found,component,necessary checked⟩

-- The operands are already converted and defaults have been filled.
-- Quantify over all legal alias patterns in a single fresh call state.
def Entry (l : Layout) (clauses : Clauses) (project : Control.Project Value)
    (p : Functions.Program) (header : Header) (b : Functions.Body) (q : Flow.Config b.machine) :=
  ∃ store site, ∃ (vs : List Value) (xs : List Parts),
    HEq q (Control.config project store (.call header.key site vs) [] 0) ∧
    (∀ ref ∈ Production.Authority.exposed store.shared (vs ++ header.key.2.map Prod.snd),
      ref.generation < store.next) ∧
    (∀ pair ∈ header.key.2, Scope.bytes pair.2.bits) ∧
    arguments l p header b q vs xs ∧ accepts store header xs clauses

end Production.Standard.General.Source.Sequence.Fold.Incoming

