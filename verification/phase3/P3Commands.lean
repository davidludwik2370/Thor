import P3Meaning
import P3Argv

/- Input.argv excludes argv[0] (the executable). It retains the command,
   all build flags, separators, and runtime arguments in their original
   order. Only an explicit generation request omits the backend check. -/
namespace Production
open PartC
set_option autoImplicit false

def generation (x : Input) := x.argv.head? = some "transpile"

-- An option operand can itself spell the switch. The first separator
-- ends option processing. Never remove strings from the runtime argv.
def forCheck := Argv.checkedArgs

example : forCheck ["--output-dir","--certificate","src","--certificate","--","--certificate"] =
    ["--output-dir","--certificate","src","--","--certificate"] := by decide +kernel
example : forCheck ["--cache-dir=--certificate","--certificate","foo"] =
    ["--cache-dir=--certificate","foo"] := by decide +kernel

def paired (x : Input) : Input :=
  { x with argv := Argv.verb x.argv.tail :: forCheck x.argv.tail }

theorem checkedPair (x : Input) : ¬generation (paired x) := by
  simp [generation,paired,Argv.checkedVerb]

-- Suppress only the immediate *obligation to refuse*. The source judgment
-- and diagnostics remain available to Deferred below. An invalid source
-- never becomes a valid one by this change.
def byCommand (s : Language Input) : Language Input :=
  { s with rejects := fun p x => ¬ generation x ∧ s.rejects p x }

theorem validUnchanged (s : Language Input) (p x) :
    (byCommand s).valid p x ↔ s.valid p x := Iff.rfl

theorem checkedUnchanged (s : Language Input) (p x) (h : ¬ generation x) :
    (byCommand s).rejects p x ↔ s.rejects p x := and_iff_right h

def explained (d : Boundary) (a : Attempt) (x : Input) (ds : List Notice) :=
  ds ≠ [] ∧ d.thor.diagnoses a.platform x ds ∧ reported (d.originals a.platform x) ds ∧
  ∃ n ∈ ds, d.appropriate a.platform x n

-- A successful generation command cannot have run the final backend.
-- Host-helper compilation belongs to hostTrace, not launches.
def generationOnly (y : Target) := y.command = none ∧ y.launches = []

def Deferred (raw : Language Input) (d : Boundary) :=
  ∀ a x, d.admitted a x → generation x → raw.rejects a.platform x →
    d.admitted a (paired x) ∧ raw.rejects a.platform (paired x) ∧
    (∀ ds, explained d a (paired x) ds → ∃ n ∈ ds, d.appropriate a.platform x n) ∧
    match d.native a x with
    | .refused ds => explained d a x ds
    | .done y => generationOnly y ∧ ¬d.odin.valid a.platform y
    | .failed _ | .diverged => False

-- A completed release must include this stronger result in addition to
-- the original Universal. It cannot forget the generation-only path.
def CheckedDelivery (raw : Language Input) (d : Boundary) :=
  Universal d ∧
  ∀ a x, d.admitted a x → generation x → raw.rejects a.platform x →
    (∃ ds, d.native a (paired x) = .refused ds ∧ explained d a (paired x) ds ∧
      ∃ n ∈ ds, d.appropriate a.platform x n) ∧
    ((∃ ds, d.native a x = .refused ds ∧ explained d a x ds) ∨
     ∃ y, d.native a x = .done y ∧ generationOnly y ∧ ¬d.odin.valid a.platform y)

theorem includeDeferred {raw : Language Input} {d : Boundary}
    (commands : d.thor = byCommand raw) (base : Universal d) (deferOK : Deferred raw d) :
    CheckedDelivery raw d := by
  refine ⟨base,fun a x admitted emit rejected => ?_⟩
  obtain ⟨domain,bad,matched,actual⟩ := deferOK a x admitted emit rejected
  have err : d.thor.rejects a.platform (paired x) := by
    rw [commands,checkedUnchanged raw _ _ (checkedPair x)]
    exact bad
  obtain ⟨ds,result,why⟩ := base.2.2.2 a _ domain err
  refine ⟨⟨ds,result,why,matched ds why⟩,?_⟩
  cases h : d.native a x <;> rw [h] at actual
  · exact .inr ⟨_,rfl,actual⟩
  · exact .inl ⟨_,rfl,actual⟩
  · exact actual.elim
  · exact actual.elim

theorem cannotExecute {raw d} (ok : CheckedDelivery raw d) {a x t}
    (adm : d.admitted a x) (emit : generation x) (bad : raw.rejects a.platform x)
    (got : d.native a x = .done t) :
    ¬d.odin.valid a.platform t ∧ (delivered d a (paired x)).1 = none := by
  obtain ⟨⟨_,no,_⟩,rest⟩ := ok.2 a x adm emit bad
  rcases rest with ⟨_,h,_⟩ | ⟨_,h,_,invalid⟩
  · rw [got] at h; contradiction
  · rw [got] at h
    cases h
    exact ⟨invalid,by simp [delivered,no]⟩

end Production
