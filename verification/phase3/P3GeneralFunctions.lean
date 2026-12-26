import P3GeneralParameterUse

namespace Production.Standard.General.Functions
open PartC Safety History Linking
set_option autoImplicit false

-- The location check covers all subviews, including views acquired
-- through a different parameter. Checking only writes to input names
-- would lose this property as soon as a local alias was introduced.
def privateStep (initial : Heap) (r : Row) :=
  Agreement.modifies r → ∀ w, accessed r.op = some w → initial.next ≤ w.base.generation

def preserves (initial after : Heap) :=
  initial.next ≤ after.next ∧ after.shared.external = initial.shared.external ∧
  ∀ a : Ref, a.generation < initial.next →
    after.shared.objects.lookup a = initial.shared.objects.lookup a ∧
    after.shared.owners.lookup a = initial.shared.owners.lookup a

-- Compare the caller just outside the activation, before any caller
-- continuation (including the expiry of caller loans). The scratch
-- allocator may consume generation numbers, but only the independently
-- published roots may remain. Table order among new cells is immaterial.
def added {α : Type} (cut : Nat) (table : List (Ref × α)) :=
  (table.map Prod.fst).filter (fun r => cut ≤ r.generation)

structure ReturnFrame (entry : Heap) (out : Return) : Prop where
  old : preserves entry out.caller
  fresh : Fresh out.caller
  loans : out.caller.shared.loans = entry.shared.loans
  pins : out.caller.shared.pins = entry.shared.pins
  callbacks : out.caller.shared.callbacks = entry.shared.callbacks
  objects : (added entry.next out.caller.shared.objects).Perm
    (out.owners.map fun d => d.published.base)
  tickets : (added entry.next out.caller.shared.owners).Perm
    (out.owners.map fun d => d.published.base)

-- An extra live block or release ticket cannot be justified by a
-- scalar return, or by a delivery unrelated to the actual results.
theorem reachable {entry last vs out} {r : Ref} (frame : ReturnFrame entry out)
    (paid : Inventory last vs out) (recent : entry.next ≤ r.generation)
    (live : r ∈ out.caller.shared.objects.map Prod.fst ∨
      r ∈ out.caller.shared.owners.map Prod.fst) :
    ∃ path, At out.caller out.results path r := by
  have found : r ∈ out.owners.map (fun d => d.published.base) := by
    rcases live with obj|ticket
    · exact frame.objects.mem_iff.mp (List.mem_filter.mpr ⟨obj,decide_eq_true recent⟩)
    · exact frame.tickets.mem_iff.mp (List.mem_filter.mpr ⟨ticket,decide_eq_true recent⟩)
  obtain ⟨d,mem,rfl⟩ := List.mem_map.mp found
  obtain ⟨path,_,atResult⟩ := paid.used d mem
  exact ⟨path,atResult⟩

structure Body where
  machine : Flow.Machine
  labels : Labels machine
  inputs : Flow.Config machine → Prop
  publish : Flow.Config machine → List Value → Return → Prop

-- Inputs here denote *all* well-typed entries to this specialization,
-- including every admissible non-nil callback and nil when nullable.
-- A header-only relaxation must be valid for every execution on every
-- such entry, including paths which do not return.
def untouched (b : Body) (q : Flow.Config b.machine) (a : Ref) :=
  ∀ xs t, Recorded b.labels q xs t → ∀ e, Flow.Tried b.machine t e →
    ∀ w, accessed e.access = some w → ¬sameAllocation w.base a

def validArgument (b : Body) (q : Flow.Config b.machine) (inspected : Bool) (w : Window) :=
  w.present q.1.shared ∨ (inspected ∧ untouched b q w.base)

theorem mayRead {b q inspected w xs t e a} (valid : validArgument b q inspected w)
    (path : Recorded b.labels q xs t) (next : Flow.Tried b.machine t e)
    (touch : accessed e.access = some a) (alias : sameAllocation a.base w.base) :
    w.present q.1.shared :=
  valid.resolve_right (fun lifted => lifted.2 xs t path e next a touch alias)

structure PureBody (b : Body) : Prop where
  checked : Safety.Checked b.labels b.inputs b.publish
  prefixes : ∀ q xs t, b.inputs q → Recorded b.labels q xs t →
    preserves q.1 t.1 ∧ ∀ e, Flow.Tried b.machine t e → privateStep q.1 (row b.labels.paths t e)
  exits : ∀ q xs t, b.inputs q → Recorded b.labels q xs t → ∀ choice vs,
    Flow.perform b.machine t.1 (b.machine.next t.2 choice) = .inl (.returned vs) →
    ∀ out, b.publish t vs out → ReturnFrame q.1 out

theorem noAliasWrite {b q xs t e w} (ok : PureBody b) (start : b.inputs q)
    (path : Recorded b.labels q xs t) (next : Flow.Tried b.machine t e)
    (touch : accessed e.access = some w) (preexisting : w.base.generation < q.1.next) :
    ¬Agreement.modifies (row b.labels.paths t e) :=
  fun change => Nat.not_le_of_lt preexisting ((ok.prefixes q xs t start path).2 e next change w touch)

-- References retain the concrete substitution in Callee. An indirect
-- call also identifies the formal position, not just its source name.
structure Edge where
  caller : Callee
  slot : Option Nat
  selected : Callee
  expected : Signature Ground

structure Program where
  permissions : ParameterUse.Facts
  head : Callee → Option (Head Ground)
  body : Callee → Option Body
  edges : Edge → Prop
  effects : Callee → Staging.Effect → Prop

def graph (p : Program) : Staging.Graph where
  direct := p.effects
  calls k j := ∃ e, p.edges e ∧ e.caller = k ∧ e.selected = j

def matchesSlot (h : Head Ground) (ty : Signature Ground) : Option Nat → Prop
  | none => True
  | some i => ty.pureFn ∧ ∃ input, h.inputs[i]? = some input ∧ input.param.type = ty.key

def supports (p : Program) (e : Edge) :=
  ∃ a b, p.head e.caller = some a ∧ p.head e.selected = some b ∧
    a.key = e.caller ∧ b.key = e.selected ∧
    matchesSlot a e.expected e.slot ∧ ParameterUse.Fits p.permissions e.expected b

inductive Reaches (p : Program) (root : Callee) : Callee → Prop where
  | start : Reaches p root root
  | via {e} : Reaches p root e.caller → p.edges e → Reaches p root e.selected

-- Check every possible target. Body safety also applies to reachable
-- inspected helpers. Only fn activations require result promotion.
-- An ordinary helper can return a view, whose lifetime must be checked
-- by the enclosing fn. Crossing a helper boundary never hides effects.
def obligations (p : Program) (root : Callee) :=
  (∃ h, p.head root = some h ∧ h.pureFn) ∧
  ∀ k, Reaches p root k →
    (∃ h b, p.head k = some h ∧ h.key = k ∧ p.body k = some b ∧
      Proper b.labels b.inputs ∧ (h.pureFn → PureBody b)) ∧
    (∀ e, p.edges e → e.caller = k → supports p e) ∧
    (∀ effect, p.effects k effect → effect = .allocation ∨ effect = .barrier)

theorem transitive {p root k e} (ok : obligations p root) (active : Reaches p root k)
    (found : Staging.Has (graph p) k e) : e = .allocation ∨ e = .barrier := by
  induction found with
  | localEffect hit => exact (ok.2 _ active).2.2 _ hit
  | inherits call _ ih =>
    obtain ⟨edge,member,rfl,rfl⟩ := call
    exact ih (.via active member)

theorem callbacks {p root e} (ok : obligations p root) (active : Reaches p root e.caller)
    (call : p.edges e) {i} (via : e.slot = some i) :
    ∃ h b, p.head e.selected = some h ∧ h.key = e.selected ∧
      h.pureFn ∧ p.body e.selected = some b ∧ PureBody b := by
  obtain ⟨a,h,_,hit,_,_,slot,compat⟩ := (ok.2 _ active).2.1 e call rfl
  rw [via] at slot
  have pureFn : h.pureFn := compat.1.1 slot.1
  obtain ⟨actual,b,same,key,body,_,proved⟩ := (ok.2 _ (.via active call)).1
  obtain rfl := Option.some.inj (hit.symm.trans same)
  exact ⟨_,_,hit,key,pureFn,body,proved pureFn⟩

theorem cannotOmit {p root e} (ok : obligations p root) (active : Reaches p root e.caller)
    (call : p.edges e) (missing : p.body e.selected = none) : False := by
  obtain ⟨_,_,_,_,present,_⟩ := (ok.2 _ (.via active call)).1
  simp [missing] at present

end Production.Standard.General.Functions
