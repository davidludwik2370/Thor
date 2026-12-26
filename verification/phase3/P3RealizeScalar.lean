import P3RealizePlan

namespace Production.Standard.Flow.Realize
open PartC
set_option autoImplicit false

-- A finished scalar entry cannot introduce a side effect, divergence
-- or a different terminal observation, for any ABI input.
theorem immediate (h : Heap) (vs : List Value) (o : Observation) :
    Observed relation ⟨h,.finish (.normal vs),[]⟩ o ↔
      o = .finite [] (.returned vs) h.shared := by
  let start : Eval.State := ⟨h,.finish (.normal vs),[]⟩
  have ends : ∀ t, relation start t → t = .halt (.returned vs) h.shared := by
    rintro _ ⟨n,rfl⟩
    rfl
  have quiet : ∀ es q, Steps relation start es q → es = [] ∧ q = start := by
    intro es q ran
    cases ran with
    | nil => exact ⟨rfl,rfl⟩
    | cons h _ => cases ends _ h
  constructor
  · cases o with
    | finite es why final =>
      rintro ⟨q,ran,done⟩
      obtain ⟨rfl,rfl⟩ := quiet es q ran
      cases ends _ done
      rfl
    | silent es =>
      rintro ⟨q,ran,f,eq,next⟩
      have a := next 0
      rw [eq,(quiet es q ran).2] at a
      cases ends _ a
    | infinite events =>
      rintro ⟨f,eq,next⟩
      have a := next 0
      rw [eq] at a
      cases (quiet _ _ a).1
  · rintro rfl
    exact ⟨_,.nil _,0,rfl⟩

theorem answer (f : ThorScalar.File) (i : Context) {o}
    (hit : Reference.expected f i = some o) :
    ∃ vs state, o = .finite [] (.returned vs) state := by
  unfold Reference.expected at hit
  split at hit <;> try split at hit
  all_goals first | contradiction | cases hit; exact ⟨_,_,rfl⟩

theorem scalarAgreement (f : ThorScalar.File) :
    describes (Reference.scalar f) ((scalar f).program []) := by
  refine ⟨rfl,?_,?_,fun _ _ _ => Iff.rfl,fun _ => Iff.rfl⟩
  · intro i
    change (Reference.expected f i).isSome ↔ ∃ e, scalarEntry f i = some e
    cases eq : Reference.expected f i with
    | none => simp [scalarEntry,eq]
    | some o =>
      obtain ⟨vs,s,rfl⟩ := answer _ _ eq
      exact ⟨fun _ => ⟨⟨⟨s,0⟩,.finish (.normal vs)⟩,by simp [scalarEntry,eq]⟩, fun _ => rfl⟩
  · intro i enabled o
    obtain ⟨z,eq⟩ := Option.isSome_iff_exists.mp (show (Reference.expected f i).isSome from enabled)
    obtain ⟨vs,s,rfl⟩ := answer _ _ eq
    change Reference.expected f i = some o ↔ ∃ e, scalarEntry f i = some e ∧
      Observed relation ⟨e.initial,e.body,[]⟩ o
    have entered : scalarEntry f i = some ⟨⟨s,0⟩,.finish (.normal vs)⟩ := by
      simp [scalarEntry,eq]
    rw [eq]
    constructor
    · intro h
      exact ⟨_,entered,(immediate _ _ _).mpr (Option.some.inj h).symm⟩
    · rintro ⟨e,hit,seen⟩
      cases Option.some.inj (hit.symm.trans entered)
      exact congrArg some ((immediate _ _ _).mp seen).symm

theorem fast {p i sheets more w file} (clean : Locals.errors sheets = [])
    (found : Reference.readFile p (Reviewed.canonical i) = some file) :
    Bridge.Pair w more p i ((Load.Bound.withImports (rules more)).start p i sheets) := by
  simp only [Locals.Rules.start,Load.Bound.withImports,rules,clean,plan,found]
  exact .scalar found (scalarAgreement _)

end Production.Standard.Flow.Realize
