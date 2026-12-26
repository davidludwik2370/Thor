import P3GeneralSourceEquations

/- A resolved constructor determines one operation on arbitrary child
   terms. Build the dictionary from these local equations. No candidate
   implementation, execution trace, or preassembled body is an input. -/
namespace Production.Standard.General.Source.Equations
open PartC Control
open scoped Classical
set_option autoImplicit false

variable {α : Type} {files : List Frontend.Unit} {cmd : Argv.Command}
  {rule : Rule α} {form : Wiring.Form}

-- The equation may be partial outside this operand partition. Inside it
-- all substitutions must work, including a child skipped by the parent.
def Defined (rule : Rule α) (owner : Mixed.Owner) (o : Occurrence)
    (ins : List Wiring.Pack) (out : Wiring.Pack) :=
  ∀ args, args.length = ins.length → (rule owner o ins out args).isSome

-- Only terms of the given arity are supplied by a typed application.
-- There is no fallback operation for missing source semantics.
noncomputable def operation {k o ins out} (ok : Defined rule k o ins out) : Fragment α :=
  ⟨fun xs ys => xs = ins.map Wiring.types ∧ ys = Wiring.types out,
    fun args => if h : args.length = ins.length then
      (rule k o ins out args).get (ok args h)
    else Resolved.malformed "operand arity"⟩

noncomputable def derive (rule : Rule α) (root : Wiring.Form) : Mixed.Basis α :=
  fun k o => do
    let .atUse here ins out _ ← Mixed.locate root o.position
    guard (here = o)
    if ok : Defined rule k o ins out then
      return ⟨ins,out,operation ok⟩
    else none

theorem localLaw {o d} (found : Mixed.atUse cmd (derive rule form) o = some d) :
    agrees cmd rule o d.inputs d.output d.fragment := by
  unfold Mixed.atUse at found
  obtain ⟨k,owner,selected⟩ := Option.bind_eq_some_iff.mp found
  unfold derive at selected
  obtain ⟨⟨x,ins,out,xs⟩,_,hit⟩ := Option.bind_eq_some_iff.mp selected
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  split at hit
  · cases hit
    intro args size
    rw [owner,Option.bind_some]
    simp [operation,size]
  · contradiction

-- The only premises are local. Check file origin, dialect, exact
-- input partition and equation domain recursively on the source form.
inductive Covered (files : List Frontend.Unit) (cmd : Argv.Command) (rule : Rule α) :
    Wiring.Form → Prop where
  | node {o : Occurrence} {k out} (xs : List Wiring.Form) :
      FileRules.atSite files o.atSource = some o.source →
      admissible o → Mixed.route cmd o = some k →
      Defined rule k o (xs.map Wiring.output) out →
      (∀ child ∈ xs, Covered files cmd rule child) →
      Covered files cmd rule (.atUse o (xs.map Wiring.output) out xs)

private theorem pair {β : Type} (r : Wiring.Form → β → Prop) (xs : List Wiring.Form)
    (ok : ∀ x ∈ xs, ∃ y, r x y) :
    ∃ edges : List (Wiring.Form × β), edges.map Prod.fst = xs ∧
      ∀ e ∈ edges, r e.1 e.2 := by
  induction xs with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons x rest ih =>
    obtain ⟨y,hit⟩ := ok x List.mem_cons_self
    obtain ⟨es,rfl,ready⟩ := ih (fun z mem => ok z (List.mem_cons_of_mem _ mem))
    exact ⟨(x,y)::es,rfl,by simpa using And.intro hit ready⟩

private theorem compose {root : Wiring.Form} (h : Covered files cmd rule form)
    (placed : Mixed.branches form) (path : Mixed.locate root (Mixed.position form) = some form) :
    ∃ tree, NameRules.CheckedForm (Mixed.dictionary files cmd (derive rule root))
      (Mixed.operands cmd (derive rule root)) form tree := by
  induction h with
  | @node o k out xs src legal owner defined _ ih =>
    let ins := xs.map Wiring.output
    let d : Mixed.Local α := ⟨ins,out,operation defined⟩
    have here : Mixed.atUse cmd (derive rule root) o = some d := by
      simp only [Mixed.position] at path
      simp [Mixed.atUse,owner,derive,path,guard,defined,d,ins]
    obtain ⟨es,children,assembled⟩ := pair
      (NameRules.CheckedForm (Mixed.dictionary files cmd (derive rule root))
        (Mixed.operands cmd (derive rule root))) xs (by
          intro x mem
          obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp mem
          obtain ⟨pos,valid⟩ := Mixed.child placed i lt
          apply ih _ (List.getElem_mem lt) valid
          rw [pos,Mixed.locate]
          simp only [Mixed.position] at path
          simp [path,lt])
    have types : es.map (fun e => Wiring.output e.1) = ins := by
      simp [ins,← children,Function.comp_def]
    refine ⟨.apply o d.fragment (es.map Prod.snd),?_⟩
    have exactNode := NameRules.CheckedForm.node (atUse := o) (f := d.fragment)
      (out := out) (s := Mixed.dictionary files cmd (derive rule root))
      (rule := Mixed.operands cmd (derive rule root)) es
      ⟨d,here,types,rfl,fun _ _ => Iff.rfl,fun _ => rfl⟩
      ⟨legal,d.fragment,by
        have side := Mixed.aligned owner
        cases flag : Mixed.delegated k <;>
          simp [Mixed.dictionary,FileRules.restrict,src,side,flag,owner,here],
        fun _ _ => Iff.rfl,fun _ => rfl⟩
      ⟨congrArg (List.map Wiring.types) types,rfl⟩ assembled
    rw [children,types] at exactNode
    exact exactNode

theorem assemble (placed : Mixed.positioned form) (h : Covered files cmd rule form) :
    ∃ tree, Specified files cmd rule (derive rule form) form tree := by
  have pos := placed
  rw [Mixed.positioned,Bool.and_eq_true,List.isEmpty_iff] at pos
  obtain ⟨tree,typed⟩ := compose (root := form) h pos.2 (by rw [pos.1,Mixed.locate])
  exact ⟨tree,⟨placed,typed⟩,fun _ _ _ hit => localLaw hit⟩

theorem determined (placed : Mixed.positioned form) (h : Covered files cmd rule form) :
    ∃ term, meaning cmd rule form = some term ∧
      ∀ basis tree, Specified files cmd rule basis form tree → evaluate tree = term := by
  obtain ⟨tree,ok⟩ := assemble placed h
  exact ⟨evaluate tree,prescribed ok,fun _ _ other => replace other ok⟩

-- Recover the very same obligations from ANY successful dictionary.
-- Thus deriving a dictionary cannot restrict the domain of the old law.
private theorem recover {tree : Node α} {basis : Mixed.Basis α}
    (typed : NameRules.CheckedForm (Mixed.dictionary files cmd basis)
      (Mixed.operands cmd basis) form tree)
    (ok : ∀ o d, Uses o tree → Mixed.atUse cmd basis o = some d →
      agrees cmd rule o d.inputs d.output d.fragment) :
    Covered files cmd rule form := by
  have origin : ∀ o, Uses o tree → FileRules.atSite files o.atSource = some o.source :=
    fun _ => FileRules.anchored (NameRules.connects typed)
  induction typed with
  | @node o f out es actual respects _ sub ih =>
    obtain ⟨d,hit,same,rfl,_⟩ := actual
    have law := ok _ _ .here hit
    obtain ⟨owner,which,_⟩ := Option.bind_eq_some_iff.mp hit
    have source := origin o .here
    rw [← show (es.map Prod.fst).map Wiring.output = es.map (fun e => Wiring.output e.1)
        by simp [Function.comp_def]]
    refine .node _ source respects.1 which ?_ ?_
    · intro args size
      have ports : (es.map Prod.fst).map Wiring.output = d.inputs := by
        simpa [Function.comp_def] using same
      have full := law args (size.trans (congrArg List.length ports))
      rw [which,Option.bind_some] at full
      rw [ports,full]
      rfl
    · intro x mem
      obtain ⟨e,inside,rfl⟩ := List.mem_map.mp mem
      apply ih e inside
      · exact fun _ _ used => ok _ _ (.child (List.mem_map_of_mem inside) used)
      · exact fun _ used => origin _ (.child (List.mem_map_of_mem inside) used)

theorem exactDomain :
    (∃ basis tree, Specified files cmd rule basis form tree) ↔
      Mixed.positioned form ∧ Covered files cmd rule form := by
  constructor
  · rintro ⟨_,_,⟨placed,typed⟩,law⟩
    exact ⟨placed,recover typed law⟩
  · rintro ⟨placed,h⟩
    exact ⟨_,assemble placed h⟩

end Production.Standard.General.Source.Equations
