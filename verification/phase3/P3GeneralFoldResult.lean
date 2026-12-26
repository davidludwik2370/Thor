import P3GeneralFoldCall

namespace Production.Standard.General.Source.Sequence.Fold
open PartC Application Application.Callable
set_option autoImplicit false

open Staging.Publication Standard.Graph

-- The helper's references are logical names within an image. The domain
-- contains exactly the reachable cells of its own returned value, with
-- no missing descendants or unrelated scratch cells. A static constant
-- is read through this image. Its keys grant no caller release rights.
def SourceHeap (z : Host.End) (v : Value) := Authority.enter z.final [v]

structure ImageOf (z : Host.End) (x : Staging.Image) : Prop where
  answer : z.reason = .returned [x.value]
  contents : Complete z.final [x.value]
  stored : Captured (SourceHeap z x.value) x
  distinct : (keys x.cells).Nodup
  covers : ∀ p a, Safety.At (SourceHeap z x.value) [x.value] p a → a ∈ keys x.cells

-- Publication depends on the original use. The same logical bytes
-- can be a static string or a fresh, independently owned runtime copy.
inductive Published where
  | discarded
  | constant (image : Staging.Image)
  | operand (image : Staging.Image)
  | value (v : Value)

inductive Deliver (u : Use) (s : Storage) (z : Host.End) (entry : Heap) :
    Heap → Published → Prop where
  | statement {vs} : u.need = .statement → z.reason = .returned vs →
      Deliver u s z entry entry .discarded
  | constant {x} : u.constant → portable true s → ImageOf z x →
      (s = .fixed → x.value.references = []) →
      Deliver u s z entry entry (.constant x)
  | operand {x} : u.need ≠ .statement → u.intermediate → portable false s → ImageOf z x →
      (s = .fixed → x.value.references = []) →
      Deliver u s z entry entry (.operand x)
  | direct {v} : u.need ≠ .statement → u.runtime →
      portable false s → z.reason = .returned [v] → Scope.bytes v.bits → v.references = [] →
      Deliver u s z entry entry (.value v)
  | owned {x m after out} : u.need ≠ .statement → u.runtime →
      (s = .literal ∨ s = .backing) → ImageOf z x →
      Materialized (SourceHeap z x.value) entry after x m out →
      Deliver u s z entry after (.value out)

-- A required input stays within the host computation. It neither
-- publishes a named constant nor allocates a runtime copy.
theorem withinHost {u s z h k out} (d : Deliver u s z h k out) (input : u.intermediate) :
    k = h ∧ ∃ x, out = .operand x ∧ ImageOf z x := by
  cases d with
  | operand _ _ _ image _ => exact ⟨rfl,_,rfl,image⟩
  | statement eq _ | constant eq _ _ _ | direct _ eq _ _ _ _ | owned _ eq _ _ _ =>
    cases e : u.demand <;> simp [Use.need,Use.intermediate,Use.constant,Use.runtime,e] at input eq <;>
      split at eq <;> contradiction

theorem noEdge {h : Heap} {v : Value} (empty : v.references = []) {p r}
    (edge : Safety.At h [v] p r) : False := by
  induction edge with
  | root get ref =>
    obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? get)
    simp [empty] at ref
  | child _ _ _ ih => exact ih

-- Each use starts from its actual caller heap. Even reuse of the same
-- host reply cannot reuse a caller's earlier allocation.
theorem freshResult {u s z h k v} (done : Deliver u s z h k (.value v))
    {p a} (edge : Safety.At k [v] p a) :
    h.next ≤ a.generation ∧ a.generation < k.next ∧
    ∃ w : Window, w.base = a ∧ w.owns k.shared := by
  cases done with
  | direct _ _ _ _ _ empty =>
    exact (noEdge empty edge).elim
  | owned _ _ _ _ copy =>
    obtain ⟨w,base,ticket,lo⟩ := owner copy edge
    exact ⟨lo,(owns copy.image copy.movedCells edge).2.1,w,base,ticket⟩

theorem independent {u s z h k t a b p q x y}
    (one : Deliver u s z h k (.value a)) (two : Deliver u s z k t (.value b))
    (first : Safety.At k [a] p x) (second : Safety.At t [b] q y) :
    ¬ sameAllocation x y :=
  fun eq => Nat.ne_of_lt (Nat.lt_of_lt_of_le (freshResult one first).2.1
    (freshResult two second).1) eq.2

-- Join selection, ordinary source evaluation and result exposure.
-- The caller cannot choose a different image or process to satisfy a
-- successful schedule, including on a memo hit.
def Produced (c : Context) (cfg : Config) (r : Request) (h : Header) (s : Storage)
    (entry after : Heap) (out : Published) (log : List Effect) :=
  Selected c r h s ∧
  ∃ d z, policy cfg (Static.job (site c cfg r s) h) = .execute d ∧
    Host.Process.result (launch c r.atUse r.placed h.key r.choices) = some z ∧
    z.effects = log ∧ Deliver r.demand s z entry after out

theorem continues {α : Type} {c cfg r h s entry after out log}
    (hit : Produced c cfg r h s entry after out log)
    (off keep : Steps α) (next : List Value → Shared → Steps α) (w es) :
    Static.compile (site c cfg r s) true off keep next =
      some (.stage (Static.job (site c cfg r s) h) off keep next) ∧
    ∃ z vs,
      Host.Process.result (launch c r.atUse r.placed h.key r.choices) = some z ∧
      Deliver r.demand s z entry after out ∧
      Host.answer (if r.demand.need == .statement then .statement else .value) z.reason = some vs ∧
      Flow.resolve w es (plan cfg (.stage (Static.job (site c cfg r s) h) off keep next)) =
        decision (finish cfg (next vs z.final) (es ++ log)) := by
  refine ⟨selectedJob hit.1 _ _ _,?_⟩
  obtain ⟨_,d,z,scheduled,observed,rfl,done⟩ := hit
  have mode : d = if r.demand.need == .statement then .statement else .value := by
    have general {m b n t d} (good : Staging.schedule m b true n t = .execute d) :
        d = if n == .statement then .statement else .value := by
      simp only [Staging.schedule,Bool.not_true,Bool.false_eq_true,ite_false,Bool.and_eq_true] at good
      split at good
      · exact (Staging.Plan.execute.inj good).symm
      · split at good <;> contradiction
    exact general scheduled
  have reply : ∃ vs, Host.answer d z.reason = some vs := by
    rw [mode]
    cases done with
    | statement action ok => simp [action,ok,Host.answer]
    | constant need _ image _ =>
      have notVoid : r.demand.need ≠ .statement := by
        cases e : r.demand.demand <;> simp_all only [Use.need,Use.constant,Bool.false_eq_true] <;> decide
      simp [image.answer,notVoid,Host.answer]
    | direct ne _ _ ans _ _ => simp [ne,ans,Host.answer]
    | owned ne _ _ image _ | operand ne _ _ image _ => simp [ne,image.answer,Host.answer]
  obtain ⟨vs,valid⟩ := reply
  refine ⟨z,vs,observed,done,mode ▸ valid,?_⟩
  rw [agrees,finish,scheduled]
  have got : Host.Process.result (Static.job (site c cfg r s) h).process = some z := observed
  simp only [got,valid]

-- An unmet constant or #run obligation cannot silently become an
-- optional runtime call. Inactive branches do not make requests.
theorem refused {α : Type} {c : Context} {cfg : Config} {r : Request} {h : Header} {s : Storage}
    (required : r.demand.need ≠ .optional)
    (absent : ¬ Known (inputs r.placed h.key) ∨ r.demand.target ≠ c.host ∨ ¬ r.demand.inside cfg ∨
      ¬ inputTypes c.types (r.declaration h.key).runtime)
    (off keep : Steps α) (next es) :
    finish cfg (.stage (Static.job (site c cfg r s) h) off keep next) es =
      .error ⟨"check","phase-run",r.atUse,[]⟩ [] := by
  apply mandatory (j := Static.job (site c cfg r s) h) rfl required
  intro d ran
  obtain ⟨inside,known,native,eligible,_⟩ := demanded ran
  rcases absent with a|a|a|a
  · exact a known
  · exact a native
  · exact a inside
  · exact a eligible

-- Actions can differ after staging. For the same source request and
-- flags they cannot change what the host is required to produce.
theorem sameCommand (cmd : Argv.Command) (action : ThorShipPlan.Action)
    (c r h s entry after out log) :
    Produced c (profile {cmd with action}) r h s entry after out log ↔
    Produced c (profile cmd) r h s entry after out log := Iff.rfl

-- A nested call consumes the helper's logical value before any copy to
-- the caller. A #runtime marker between the two calls withholds it.
def asInput (cfg : Config) (barrier : Bool) (store : Shared) (v : Value) : Operands :=
  ⟨store,[exposed cfg barrier (some v)],[]⟩

theorem parent {u s z entry after out} (done : Deliver u s z entry after out)
    (value : u.need ≠ .statement) (cfg : Config) (barrier : Bool) :
    ∃ v, z.reason = .returned [v] ∧
      (Known (asInput cfg barrier z.final v) ↔ barrier = false ∨ cfg.mode = .override) := by
  suffices ∃ v, z.reason = .returned [v] ∧ Complete z.final [v] by
    obtain ⟨v,reason,complete⟩ := this
    refine ⟨v,reason,?_⟩
    by_cases allow : barrier = false ∨ cfg.mode = .override
    · have yes : exposed cfg barrier (some v) = some v := by
        rcases allow with a|a <;> simp [exposed,a]
      exact ⟨fun _ => allow,fun _ =>
        ⟨[v],[],by simp [asInput,yes,supplied],rfl,complete⟩⟩
    · obtain ⟨marked,ordinary⟩ := not_or.mp allow
      have no : exposed cfg barrier (some v) = none := by
        have yes : barrier = true := by cases barrier <;> simp_all
        simp [exposed,yes,ordinary]
      exact ⟨fun k => (missing (.inl (by simp [asInput,no])) k).elim,fun a => (allow a).elim⟩
  cases done with
  | statement eq _ => exact (value eq).elim
  | constant _ _ full _ | operand _ _ _ full _ | owned _ _ _ full _ => exact ⟨_,full.answer,full.contents⟩
  | direct _ _ _ reason bytes empty =>
    refine ⟨_,reason,by simpa using bytes,?_⟩
    exact fun _ _ edge => (noEdge empty edge).elim

end Production.Standard.General.Source.Sequence.Fold


