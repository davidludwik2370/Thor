import P3FinalClaim

/- Interface regressions only. No installation or source result is supplied. -/
namespace Production.Standard.Final
open PartC
set_option autoImplicit false

variable {src : Source} {s : Endpoint}
  {p : Platform} {x : Input} {i : Origins.Prepared} {r : Reading}

-- No parsing, judgment or successful compilation premise may enter here.
example (h : Claim src s) (e : Scope.Entry s.tools.equipment p x i) :
    ∃ reading, src p x i reading := h.coverage.read p x i e

-- Every reading, including an alternative to the chosen representative.
example (h : Claim src s) (e : Scope.Entry s.tools.equipment p x i) (v : src p x i r) :
    ∃ d, Result r d := h.coverage.classified p x i r e v

example (h : Claim src s) (e : Scope.Entry s.tools.equipment p x i) (v : src p x i r)
    (d : Option Decision) (a : Result r d) :
    Agrees (i.settings p) (d.map (collect src p x i)) (book src s.tools.equipment p x) :=
  h.coverage.agreement p x i r d e v a

example (h : Claim src s) : Correct (book src s.tools.equipment) s.tools := h.commands

-- A terminating reading cannot agree with a missing answer, or the reverse.
example (o : Options) (b : Behavior) : Agrees o (some (.valid b)) none = False := rfl
example (o : Options) (c : Cause) : Agrees o (some (.invalid c [])) none = False := rfl
example (o : Options) (d : Decision) : Agrees o none (some (o,d)) = False := rfl
example (o : Options) (b : Behavior) (c : Cause) :
    Agrees o (some (.valid b)) (some (o,.invalid c [])) = False := rfl
example (o o' : Options) (b b' : Behavior) :
    Agrees o (some (.valid b)) (some (o',.valid b')) =
      (o' = o ∧ Editing.Equivalent [] b b') := rfl

-- The very result licensing a log must also supply the observations.
-- In particular identical host output cannot justify a changed result.
example (a b : Behavior) (es : List Effect) (h : paired a b es) :
    b.host es ∧ a.publicNames = b.publicNames ∧ a.permits = b.permits ∧
      (Vetting.Safe a.memory ↔ Vetting.Safe b.memory) :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2.2.1⟩

example (a b : Behavior) (es : List Effect) (atCall : Context)
    (allowed : a.permits atCall) (obs : Observation)
    (extra : b.may atCall obs) (absent : ¬∃ o, a.may atCall o ∧ Corrections.rebase [] o = obs) :
    ¬paired a b es :=
  fun h => absent (((h.2.2.2.2.1 atCall allowed obs).1).mp extra)

end Production.Standard.Final
