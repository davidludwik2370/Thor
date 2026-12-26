import P3ServiceCalls
import P3RichProofs

namespace Production.Standard.Calls.Service
open PartC
set_option autoImplicit false

-- Name resolution remains local even for two identical bare spellings.
-- Replacing the declaring file changes the opening, not the callee text.
theorem selectedFrom {c : Check} {pkg q name} (hit : visible c pkg q name) :
    name ∈ pkg.members ∧ ∃ o ∈ c.catalogue.services,
      o.lib = pkg ∧ (match q with
        | none => name ∈ o.selected
        | some _ => o.qualifier = q) := by
  cases q <;> exact Library.provenance.mp (Bool.and_eq_true_iff.mp hit).2

-- Arguments bind by label but evaluated expressions stay in source
-- order. Keep the nodes, including all locations, even for a named value.
def payload : List Node → List Node
  | k::eq::tail => if eq.text == "=" then tail else k::eq::tail
  | xs => xs

private theorem one {keys prev next xs} (step : label keys prev xs = some next) :
    next.1.map Prod.snd = payload xs :: prev.1.map Prod.snd := by
  obtain ⟨seen,named⟩ := prev
  cases xs with
  | nil => simp [label,guard,Option.bind_eq_some_iff] at step
  | cons k more =>
    cases more with
    | nil =>
      simp [label,guard,Option.bind_eq_some_iff] at step
      obtain ⟨_,_,_,rfl⟩ := step
      rfl
    | cons eq tail =>
      by_cases equal : eq.text = "="
      · simp [label,guard,equal,Option.bind_eq_some_iff] at step
        obtain ⟨_,rfl⟩ := step
        simp [payload,equal]
      · simp [label,guard,equal,Option.bind_eq_some_iff] at step
        obtain ⟨_,_,_,rfl⟩ := step
        simp [payload,equal]

private theorem accumulated {keys prev next parts}
    (steps : List.foldlM (label keys) prev parts = some next) :
    (next.1.map Prod.snd).reverse = (prev.1.map Prod.snd).reverse ++ parts.map payload := by
  induction parts generalizing prev with
  | nil =>
    have e : prev = next := Option.some.inj steps
    simp [e]
  | cons x xs rest =>
    rw [List.foldlM_cons] at steps
    obtain ⟨y,first,later⟩ := Option.bind_eq_some_iff.mp steps
    rw [rest later,one first]
    simp

theorem actuals {keys parts args} (ok : supplied keys parts = some args) :
    args.map Prod.snd = parts.map payload ∧ args.length = parts.length := by
  obtain ⟨⟨ys,named⟩,bound,eq⟩ := Option.bind_eq_some_iff.mp ok
  have value : ys.reverse = args := Option.some.inj eq
  subst args
  have same := accumulated bound
  exact ⟨by simpa using same,by simpa using congrArg List.length same⟩

-- A positional or named width does not duplicate the producer. Cleanup
-- for each borrowed argument runs after the header has been acquired.
theorem order {x y : Expr} {a b freeX freeY} (hx : x.borrow = (a,freeX))
    (hy : y.borrow = (b,freeY)) (site p w spec) :
    rendered site p w x y spec false =
      a ++ b ++ [.format (.field p w spec),.format (.finish site 1 true)] ++ freeY ++ freeX ∧
    rendered site p w x y spec true =
      b ++ a ++ [.arrange [false,false],.format (.field p w spec),
        .format (.finish site 1 true)] ++ freeX ++ freeY := by
  simp [rendered,Expr.consume,hx,hy]

theorem stable (s : State) (fs : Package) (todo pending outer v width rest)
    (ready : s.frame.stack = v :: width :: rest) :
    advance s (.arrange [false,false]) todo pending outer fs =
      some (.advance none none
        ⟨{s.frame with stack := width::v::rest,scopes := ⟨todo,pending⟩::outer},s.saved⟩) := by
  simp [advance,ready,restore]

theorem fresh (s : State) (fs : Package) (p todo pending outer bytes rest)
    (ready : s.frame.stack = textChunk bytes :: rest) :
    advance s (.format (.finish p 1 true)) todo pending outer fs =
      some (.allocate p p.2.1 p.2.1 ⟨"string",bytes,[]⟩ fun w =>
        ⟨{s.frame with stack := .textOwner w::rest, scopes := ⟨todo,pending⟩::outer},s.saved⟩) := by
  simpa using Interpolation.combined s fs p true todo pending outer [textChunk bytes] rest
    [bytes] ready (by simp [chunk,textChunk,guard])

theorem staleRead (s : State) (fs : Package) (p todo pending outer w rest)
    (ready : s.frame.stack = .textOwner w :: rest) :
    advance s (.showInt p) todo pending outer fs =
      some (.load p w 0 w.size "string" fun data =>
        ⟨{s.frame with stack := .record data :: rest,scopes := ⟨.showInt p::todo,pending⟩::outer},s.saved⟩) := by
  simp [advance,ready]

theorem textLine (s : State) (fs : Package) (p todo pending outer bytes rest)
    (ready : s.frame.stack = textChunk bytes :: rest) :
    advance s (.showInt p) todo pending outer fs =
      some (.advance p (some (.io "stdout" (bytes ++ [10])))
        ⟨{s.frame with stack := rest,scopes := ⟨todo,pending⟩::outer},s.saved⟩) := by
  simp [advance,ready,textChunk,guard]

end Production.Standard.Calls.Service
