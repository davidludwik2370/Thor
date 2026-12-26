import P3GeneralSourceCompiled

/- A coverage test for the source interpretation itself. Classify the
   actual path through host replies before evaluating the effect of a
   missing rule. A failed job, an infinite job and an unfinished rule
   give three different conclusions. -/
namespace Production.Standard.General.Source.Raw.Audit
open PartC (Platform Input Effect Site Value)
open ThorShipReads (World)
open Compile
set_option autoImplicit false

inductive Needs : Script → Prop where
  | gap : Needs .gap
  | after {p job next z vs} : Host.Process.result job = some z →
      Host.answer .value z.reason = some vs → Needs (next vs z.final) →
      Needs (.request p job next)

theorem passesThrough {s : Script} (miss : Needs s) (w : World) (es : List Effect) :
    ∃ ds, ∀ tail, Flow.resolve w es (s.plan tail) = Flow.resolve w ds tail := by
  induction miss generalizing es with
  | gap => exact ⟨es,fun _ => rfl⟩
  | @after p job next z vs hit answer _ ih =>
    obtain ⟨ds,eq⟩ := ih (es ++ z.effects)
    exact ⟨ds,fun r => (delivers hit answer r w es).trans (eq r)⟩

theorem longer {s : Script} {n es seen out} (hit : s.sample n es seen = some out) (extra : Nat) :
    s.sample (n+extra) es seen = some out := by
  induction s generalizing es seen with
  | gap => contradiction
  | finish => exact hit
  | request p proc next ih =>
    rw [Script.sample] at hit ⊢
    obtain ⟨z,h,k⟩ := Option.bind_eq_some_iff.mp hit
    refine Option.bind_eq_some_iff.mpr ⟨z,Host.Process.stable h extra,?_⟩
    cases e : Host.answer .value z.reason with
    | none => simpa only [e] using k
    | some vs =>
      simp only [e] at k ⊢
      exact ih vs z.final k

theorem possibilities (w : World) (s : Script) (es : List Effect) (seen : List (Site × List Value)) :
    (∃ n out, s.sample n es seen = some out) ∨
    (∀ tail, Flow.resolve w es (s.plan tail) = none) ∨ Needs s := by
  induction s generalizing es seen with
  | gap => exact .inr (.inr .gap)
  | finish f => exact .inl ⟨0,⟨f,es,seen.reverse⟩,rfl⟩
  | request p job next ih =>
    cases hit : Host.Process.result job with
    | none => exact .inr (.inl (fun r => diverges ((Host.Process.diverges _).mp hit) r w es))
    | some z =>
      obtain ⟨k,done⟩ := Host.Process.finished.mp hit
      cases status : Host.answer .value z.reason with
      | none =>
        exact .inl ⟨k,⟨.invalid (Flow.jobCause p z.reason) [],es,((p,[])::seen).reverse⟩,
          by simp [Script.sample,done,status]⟩
      | some vs =>
        rcases ih vs z.final (es ++ z.effects) ((p,vs)::seen) with ⟨n,out,completed⟩|busy|missing
        · left
          refine ⟨n+k,out,?_⟩
          have enough := Host.Process.stable done n
          rw [Nat.add_comm] at enough
          simpa [Script.sample,enough,status] using longer completed k
        · exact .inr (.inl (fun r => (delivers hit status r w es).trans (busy r)))
        · exact .inr (.inr (.after hit status missing))

-- The three alternatives are disjoint even when the next rule has
-- some unimplemented branches. Only a successful actual reply can
-- make such a branch relevant.
theorem blocked {s : Script} {w : World} {es : List Effect}
    (fixed : ∀ a b, Flow.resolve w es (s.plan a) = Flow.resolve w es (s.plan b)) : ¬Needs s := by
  intro miss
  obtain ⟨ds,eq⟩ := passesThrough miss w es
  let diff := fun tag => Flow.Plan.reject ⟨"check",tag,("",0,0),[]⟩ []
  have conflict := (eq (diff "a")).symm.trans ((fixed _ _).trans (eq (diff "b")))
  simp [diff,Flow.resolve] at conflict

theorem finished {s : Script} {n es seen out} (hit : s.sample n es seen = some out) :
    ¬Needs s := by
  let w : World := fun _ => none
  exact blocked (w := w) (es := es) fun a b => (sound w a hit).trans (sound w b hit).symm

-- Every successful unbounded discovery has a finite depth witness.
-- There is no single depth or execution limit required of all inputs.
theorem finite {w p i n out extra} (hit : (Compile.source w p i extra).sample n [] [] = some out) :
    ∃ depth, Compile.probe w p i depth n extra = some out := by
  unfold Compile.source at hit
  split at hit
  · rename_i on
    cases eq : Raw.collect w p (Requests.key i) with
    | none => rw [eq] at hit; contradiction
    | some s =>
      rw [eq] at hit
      simp only [Raw.collect,Raw.read,Bind.bind,Option.bind_eq_some_iff] at eq
      obtain ⟨fs,⟨img,cfg,q,complete,closed⟩,catalogued⟩ := eq
      obtain ⟨d,atDepth⟩ := Discovery.finite (Discovery.reached.mp complete).1
      exact ⟨d,by simpa [Compile.probe,guard,on,cfg,atDepth,closed,Replies.index,catalogued] using hit⟩
  · contradiction

variable {env : Scope.Equipment} {p : Platform} {x : Input} {i : Origins.Prepared}

noncomputable def scriptFor (p : Platform) (x : Input) (i : Origins.Prepared) (extra := 0) :=
  Compile.source (Physical.effective x) p (Reviewed.canonical i) extra

def Independent (env : Scope.Equipment) (p : Platform) (x : Input) (extra := 0) :=
  ∀ a b, language env (Compile.extend a extra) p x = language env (Compile.extend b extra) p x

-- Two hypothetical completions serve only to detect dependence. Neither
-- is ever used to decide what a program should do.
theorem distinguishes {extra : Nat} (start : Scope.Entry env p x i) (hole : Needs (scriptFor p x i extra)) :
    ¬Independent env p x extra := by
  obtain ⟨ds,eq⟩ := passesThrough hole (Physical.effective x) []
  let different := fun tag => (fun _ _ => Flow.Plan.reject ⟨"check",tag,("",0,0),[]⟩ [] : Flow.Source)
  intro independent
  have same := independent (different "first") (different "second")
  unfold scriptFor at eq
  simp only [language,Flow.selected start,Compile.agreement,eq] at same
  simp [different,Flow.resolve] at same

theorem paths (start : Scope.Entry env p x i) (extra := 0) :
    (∃ depth steps out, Compile.trial p x depth steps extra = some out) ∨
    (∀ tail, language env (Compile.extend tail extra) p x = none) ∨
    Needs (scriptFor p x i extra) := by
  rcases possibilities (Physical.effective x) (scriptFor p x i extra) [] [] with
    ⟨n,out,h⟩|busy|missing
  · obtain ⟨d,found⟩ := finite h
    exact .inl ⟨d,n,out,by simpa [Compile.trial,start.1] using found⟩
  · right; left
    intro tail
    unfold scriptFor at busy
    simp only [language,Flow.selected start,Compile.agreement,busy,Option.map_none]
  · exact .inr (.inr missing)

theorem independentExactly (start : Scope.Entry env p x i) (extra := 0) :
    Independent env p x extra ↔ ¬Needs (scriptFor p x i extra) := by
  refine ⟨fun same missing => distinguishes start missing same,?_⟩
  intro covered a b
  rcases paths start extra with ⟨d,n,out,hit⟩|busy|missing
  · exact (fromBytes start hit a).trans (fromBytes start hit b).symm
  · exact (busy a).trans (busy b).symm
  · exact (covered missing).elim

-- Stronger than independence. A completed decision needs no assumption
-- about an execution bound, but it must have an actual finite witness.
theorem decisionExactly (start : Scope.Entry env p x i) (answer : Decision) (extra := 0) :
    (∀ tail, language env (Compile.extend tail extra) p x = some (i.settings p,answer)) ↔
    ∃ d n out, Compile.trial p x d n extra = some out ∧ out.decision = answer := by
  constructor
  · intro fixed
    have same : Independent env p x extra := fun a b => (fixed a).trans (fixed b).symm
    let anyTail : Flow.Source := fun _ _ => .reject ⟨"","",("",0,0),[]⟩ []
    rcases paths start extra with ⟨d,n,out,hit⟩|busy|missing
    · exact ⟨d,n,out,hit,congrArg Prod.snd (Option.some.inj
        ((fromBytes start hit anyTail).symm.trans (fixed anyTail)))⟩
    · have impossible := (busy anyTail).symm.trans (fixed anyTail)
      contradiction
    · exact (distinguishes start missing same).elim
  · rintro ⟨_,_,_,hit,rfl⟩
    exact fromBytes start hit

-- The staged extension must preserve every ordinary leaf when there
-- are no earlier static jobs to refine its declarations.
theorem agrees {w p i s rs leaf} (active : Compile.native p i)
    (found : Raw.collect w p (Requests.key i) = some s)
    (roots : Initial.roots s = some rs) (plain : (rs.flatMap Initial.sites).eraseDups = [])
    (leafRead : Process.interpret (Requests.key i) s = some leaf) :
    Process.source w p i = some leaf ∧ Compile.source w p i = .finish leaf := by
  have ok := (Bool.and_eq_true_iff.mp active).2
  have support : Process.supported p i := by simp [Compile.native] at active; exact active.1.1
  constructor
  · simp [Process.source,support,found,leafRead]
  · have done : Compile.script (Requests.key i) s ≠ .gap := by rw [retains leafRead]; nofun
    simp [Compile.source,active,found,Compile.interpret,Initial.noWork (initial found) (unselected found) roots plain done,
      retains leafRead,Deadline.plain ok]

-- An admission check on every real input keeps unreachable scripts out
-- of the coverage requirement and includes errors as well as successes.
def Covers (e : Scope.Equipment) :=
  ∀ platform input prepared, Scope.Entry e platform input prepared →
    ¬Needs (scriptFor platform input prepared)

theorem allInputs :
    Covers env ↔ ∀ a b, language env (Compile.extend a) = language env (Compile.extend b) := by
  constructor
  · intro covered a b
    funext host req
    by_cases entry : ∃ prep, Scope.Entry env host req prep
    · obtain ⟨prep,ok⟩ := entry
      exact (independentExactly ok).mpr (covered host req prep ok) a b
    · simp [language,Flow.book,entry]
  · intro fixed host req prep ok
    apply (independentExactly ok).mp
    intro a b
    rw [fixed a b]

theorem nativeMissing {p : Platform} {x : Input}
    (start : Scope.Entry env p x i) (off : Compile.native p (Reviewed.canonical i) = false) :
    ¬Independent env p x := by
  apply distinguishes start
  simp only [scriptFor,Compile.source,off,Bool.false_eq_true,↓reduceIte]
  exact .gap

end Production.Standard.General.Source.Raw.Audit
