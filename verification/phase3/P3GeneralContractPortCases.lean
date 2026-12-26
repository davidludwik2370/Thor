import P3GeneralFoldFootprint

namespace Production.Standard.General.Source.Sequence.Fold.Incoming.Ports.Tests
open PartC (Site)
open Application.Callable
set_option autoImplicit false
set_option maxRecDepth 6000

def site (i : Nat) : Site := ("score.thor",i,i+1)
def vec := Ground.slice (.native "int")
def record := Ground.aggregate "struct" [
  ("a",.aggregate "struct" [("scores",vec),("n",.native "int")]), ("b",vec)]
def header : Header :=
  ⟨(site 0,[]),false,"odin",[⟨"p",site 1,⟨record,.inferred,none,false⟩⟩],[⟨vec,none⟩]⟩
def api : Contracts.Interface :=
  ⟨[⟨"p.a.scores",site 1,.flat⟩,⟨"p.b",site 1,.flat⟩],[⟨"",site 0,.flat⟩],none⟩
def terms : Contracts.Annotation :=
  [⟨.read,["p.a.scores"],none,site 2⟩,⟨.consume,["p.b"],none,site 3⟩,
   ⟨.returnView,["p.a.scores"],none,site 4⟩]

theorem fields (types : Layouts) : Leaves types record [("a.scores",.flat),("b",.flat)] := by
  have inner : Leaves types (.aggregate "struct" [("scores",vec),("n",.native "int")])
      [("scores",.flat)] :=
    .record (.cons (xs := [("",.flat)]) (ys := []) (.flat .scalar)
      (.cons (xs := []) (ys := []) .scalar .nil))
  exact .record (.cons (ys := [("b",.flat)]) inner
    (.cons (xs := [("",.flat)]) (ys := []) (.flat .scalar) .nil))

theorem signature (types : Layouts) :
    Matches types header api ∧ (Contracts.resolve api terms).isSome := by
  refine ⟨⟨rfl,rfl,?_,?_⟩,rfl⟩
  · exact .cons (p := input ⟨"p",site 1,⟨record,.inferred,none,false⟩⟩)
      (ys := []) (fields types) (fun _ _ => .inr (by decide)) .nil
  · exact .cons (p := output (site 0) ⟨vec,none⟩) (xs := [("",.flat)]) (ys := [])
      (.flat .scalar) (by simp [header]) .nil

theorem omitted :
    Contracts.resolve api [terms[0],terms[2]] = none ∧
    Contracts.resolve api [terms[0],terms[1],⟨.returnView,["p.b"],none,site 4⟩] = none ∧
    Contracts.resolve api [⟨.read,["p.a"],none,site 2⟩,terms[1],terms[2]] = none :=
  ⟨rfl,rfl,rfl⟩

-- Editing both the annotation and its advertised interface cannot
-- remove a real argument or turn a boolean sibling into a guard.
theorem noHiddenSlice (types : Layouts) (x : Port) (typed : x.type = vec) (xs) :
    ¬Cover types false (x::xs) [] := by
  intro h
  generalize e : ([] : List Contracts.Component) = out at h
  cases h with
  | cons vals _ _ =>
    have skip := (List.append_eq_nil_iff.mp e.symm).1
    simp only [List.map_eq_nil_iff] at skip
    subst_vars
    rw [typed] at vals
    cases vals

theorem extraFlag (types : Layouts) (h : Header) (a : Contracts.Interface)
    (ok : Matches types h a) (several : 1 < h.outputs.length) :
    a.flag = none := by
  cases found : a.flag with
  | none => rfl
  | some _ =>
    obtain ⟨_,eq,_⟩ := guarded ok found
    simp [eq] at several

theorem fakeGuard (types : Layouts) :
    ¬Matches types header {api with flag := some "ok"} := by
  intro ok
  have bad : some "ok" = none := ok.2.1
  contradiction

theorem resultNames :
    component true ⟨"out",site 5,vec⟩ ("",.flat) = ⟨"",site 5,.flat⟩ ∧
    component false ⟨"out",site 5,vec⟩ ("",.flat) = ⟨"out",site 5,.flat⟩ ∧
    component true ⟨"r",site 6,record⟩ ("a.scores",.flat) = ⟨"r.a.scores",site 6,.flat⟩ :=
  ⟨rfl,rfl,rfl⟩

theorem differentKinds {types : Layouts} {k} (alias : types k = some vec) :
    Leaves types (.slice (.declared k)) [("",.rows)] ∧
    Leaves types (.pointer false (.declared k)) [("",.emptySlot)] ∧
    Leaves types (.pointer false (bounded 2 (.declared k))) [("",.list)] ∧
    Leaves types (.pointer false (.dynamic (.declared k))) [("",.list)] :=
  have flat : Leaves types (.declared k) [("",.flat)] := .named alias (.flat .scalar)
  ⟨.rows flat,.slot flat,.list (.fixed flat),.list (.dynamic flat)⟩

theorem linked {r p k h a cs} (ok : Summarizes r p)
    (head : p.head k = some h) (ann : r.clauses k = some (a,cs)) :
    Matches r.layout.types h a := by
  obtain ⟨_,hit,valid⟩ := (ok.annotations k a cs ann).2
  rw [head] at hit
  cases hit
  exact valid

theorem forms :
    writtenClauses none = none ∧ writtenClauses (some []) = some none ∧
    writtenClauses (some [⟨[],site 1⟩]) = none ∧
    writtenClauses (some [⟨terms,site 1⟩,⟨terms,site 2⟩]) = none ∧
    writtenClauses (some [⟨terms,site 1⟩]) = some (some terms) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

def other : Attribute := ⟨"private",site 0,none⟩
def claim : Attribute := ⟨"contract",("score.thor",1,6),some terms⟩

theorem grouped :
    writtenClauses (attached (site 10) [[other,claim]].flatten) = some (some terms) ∧
    writtenClauses (attached (site 10) [[other],[claim]].flatten) = some (some terms) ∧
    writtenClauses (attached (site 10) [other]) = some none ∧
    writtenClauses (attached (site 10) [other,claim,{claim with atMember := site 7, terms := some []}]) = none :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem misplaced :
    attached (site 10) [{claim with terms := none}] = none ∧
    attached (site 10) [{claim with name := "private"}] = none ∧
    attached (site 10) [{claim with atMember := site 1}] = none ∧
    attached (site 4) [claim] = none ∧
    attached ("other.thor",10,11) [claim] = none := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem mandatory {r p k h} (ok : Summarizes r p) (head : p.head k = some h)
    (source : r.attributes k.1 = some [⟨terms,claim.atMember⟩]) :
    ∃ a, r.clauses k = some (a,terms) ∧ Matches r.layout.types h a ∧
      ∃ summary, Contracts.resolve a terms = some summary :=
  requiredClauses ok head (by rw [source]; rfl)

theorem noLostSibling {r p k j h g api} (ok : Summarizes r p)
    (one : p.head k = some h) (two : p.head j = some g) (same : k.1 = j.1)
    (first : r.clauses k = some (api,terms)) :
    r.clauses j ≠ none ∧ ∀ replacement, r.clauses j ≠ some (replacement,terms.reverse) := by
  have eq := sameSource ok (k := k) (j := j) (by simp [one]) (by simp [two]) same
  rw [first] at eq
  constructor
  · intro missing
    rw [missing] at eq
    contradiction
  · intro replacement changed
    rw [changed] at eq
    exact (by decide : terms ≠ terms.reverse) (Option.some.inj eq)

end Production.Standard.General.Source.Sequence.Fold.Incoming.Ports.Tests


