import P3Interface
import P3Pilot
import P3Physical

/- A closed calibration of the strengthened root, never the production
   instance. Two complete raw files, all cache histories, all calls and
   all initial stores. The path-specific private name is normalized. -/
namespace Production.Calibration
open PartC Pilot
open ThorInput (word Bytes)
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 2500000

def file (x : Input) : Bytes :=
  match Physical.effective x (.file x.cwd "quad.thor") with
  | some (.data bytes) => bytes
  | _ => []

def tag := "71ed4b08d881"

def contract : Interface where
  source _ x := readSource (file x)
  originals _ x := [("quad.thor",file x)]
  reader _ _ := .ask (.file "" "quad.odin") fun
    | .data bs => .done (readOutput tag bs)
    | _ => .done none
  resources _ x := (x.argv = ["check","quad.thor"] ∨ x.argv = ["transpile","quad.thor"]) ∧
    (file x = word source ∨ file x = word forbidden)
  scheduling _ := True

def artifact (check : Bool) (bytes : Bytes) : Target :=
  let files := [("quad.odin",bytes)]
  let command : ThorShipCall.Call := ("odin",["check","quad.odin","-file"],[])
  ⟨files,[],if check then some command else none,if check then [(command,files)] else [],[],[]⟩

def diagnostic : Notice :=
  ⟨"check","binding-immutable",original 83 84,[original 48 49],"Cannot write immutable storage 'a'"⟩

def unresolved (raw : Bytes) : Bytes :=
  let body := rewrite tag raw
  body.take 83 ++ word ("__thor_" ++ tag ++ "_expression_error_83_1_end") ++ body.drop 84

def generate (x : Input) : Answer Target :=
  if ((file x).drop 83).take 5 == word "a = b" then
    if x.argv.head? == some "transpile" then .done (artifact false (unresolved (file x)))
    else .refused [diagnostic]
  else .done (artifact (x.argv.head? == some "check") (rewrite tag (file x)))

def sample := contract.boundary (fun _ x => generate x)

theorem badOutput : readOutput tag (unresolved (word forbidden)) = none := by
  unfold readOutput
  rw [ite_eq_right (by decide +kernel)]

theorem okRun {a x} (valid : sample.thor.valid a x) :
    file x = word source := by
  change (readSource (file x)).accepted at valid
  apply Classical.byContradiction; intro missed
  by_cases bad : file x = word forbidden
  · rw [bad,rejectsRewrite] at valid; exact valid
  · simp [readSource,active,show file x ≠ word (prelude ++ ">" ++ arithmetic ++ tailCode) by
            rwa [← fullBytes.1],
          show file x ≠ word (prelude ++ ">" ++ arithmetic ++ "a = b\n    " ++ tailCode) by
            rwa [← fullBytes.2.1],Reading.accepted] at valid

theorem badRun {a x} (bad : contract.raw.rejects a x) : file x = word forbidden := by
  change (readSource (file x)).errors ≠ [] at bad
  apply Classical.byContradiction; intro missed
  by_cases good : file x = word source
  · rw [good,applicationAgreement.1] at bad; exact bad rfl
  · simp [readSource,active,show file x ≠ word (prelude ++ ">" ++ arithmetic ++ tailCode) by
            rwa [← fullBytes.1],
          show file x ≠ word (prelude ++ ">" ++ arithmetic ++ "a = b\n    " ++ tailCode) by
            rwa [← fullBytes.2.1],Reading.errors] at bad

theorem produced (a : Attempt) (x : Input) (ok : sample.thor.valid a.platform x) :
    sample.native a x = .done (artifact (x.argv.head? == some "check") (word generated)) := by
  change generate x = _
  have distinct : (((word source).drop 83).take 5 == word "a = b") = false := by decide +kernel
  simp [generate,okRun ok,distinct,tag,fullBytes.2.2.1]

theorem refused {a x} (bad : sample.thor.rejects a x) :
    generate x = .refused [diagnostic] ∧ sample.thor.diagnoses a x [diagnostic] := by
  obtain ⟨check,err⟩ := bad
  have eq := badRun err
  have hit : (((word forbidden).drop 83).take 5 == word "a = b") = true := by decide +kernel
  refine ⟨by simp [generate,eq,hit,show x.argv.head? ≠ some "transpile" from check],?_⟩
  change reported [("quad.thor",file x)] [diagnostic] ∧
    [diagnostic].map cause = (readSource (file x)).errors
  rw [eq,rejectsRewrite]
  refine ⟨?_,rfl⟩
  have size : 84 ≤ (word forbidden).length := by decide +kernel
  simp [reported,diagnostic,inside,original]
  refine ⟨size,?_⟩
  rintro _ _ _ rfl rfl rfl
  exact ⟨_,rfl,by decide,by omega⟩

theorem preserves (a : Platform) (x : Input) (b : Bool) (ok : sample.thor.valid a x) :
    Preserves sample.thor sample.odin a x (artifact b (word generated)) := by
  let prog := application slots
  have si : contract.source a x = .accepts prog := by
    change readSource (file x) = _
    rw [okRun ok,applicationAgreement.1]
  have ti : contract.target a (imageOf (artifact b (word generated))) = some prog := by
    change readOutput tag (word generated) = some prog
    exact applicationAgreement.2
  have src : ∀ f, (contract.source a x).allows f ↔ f prog := by
    intro f; simp [Reading.allows,si]
  let image := artifact b (word generated)
  let dst := deliveredProgram (fun p t => contract.target p (imageOf t)) a image
  let actual := {prog with hostEffects := fun h => h = image.hostTrace,
                           requiredChoices := prog.behavior}
  have eq : dst = .accepts actual := by simp only [dst,deliveredProgram,image,ti,actual]
  have permits : ∀ f, dst.allows f ↔ f actual := by
    intro f; simp [Reading.allows,eq]
  constructor
  · constructor
    · exact (imageAccepted contract _ _).mpr ⟨_,ti⟩
    · change dst.public = (contract.source a x).public
      rw [si,eq]; rfl
    · exact fun _ h => (permits _).mpr ((src _).mp h)
    · intro i h
      obtain ⟨o,r⟩ := acceptedRuns prog i ((src _).mp h)
      exact ⟨_,o,(permits _).mpr r,rfl⟩
    · rintro i _ o ⟨o',ran,eq'⟩
      rw [noMap rfl] at eq'
      subst o
      exact (src _).mpr ((permits _).mp ran)
  · intro i _ o h
    exact False.elim ((src _).mp h)
  · exact fun _ h => (src _).mpr ((permits _).mp h)

theorem law : Law sample.admitted sample.thor sample.odin sample.native where
  available a x _ valid := ⟨_,produced a x valid⟩
  behavior a x y _ valid got := by
    rw [produced a x valid] at got
    cases got
    exact preserves _ _ _ valid
  refused a x _ bad := by
    have rejected : sample.native a x = .refused [diagnostic] := (refused bad).1
    rw [rejected]
    exact ⟨by simp,(refused bad).2⟩

theorem complete : Universal sample := by
  have final : FinalLanguage sample.odin := finalImage contract
  have good := realizeBehavior sample law final
  have bad := realizeRejection sample law final
    (rejectionReport contract.source contract.originals)
  exact ⟨explicitCorrect sample good,explicitRejects sample bad,good,bad⟩

theorem deferred : Deferred contract.raw sample := by
  rintro a x ⟨⟨cmd,contents⟩,_⟩ emit err
  have bad := badRun err
  have mode : x.argv = ["transpile","quad.thor"] := by
    rcases cmd with k|k
    · simp [generation,k] at emit
    · exact k
  have fileEq : file (paired x) = file x := rfl
  refine ⟨⟨⟨.inl (by rw [paired]; simp only [mode,List.tail_cons]; decide +kernel),fileEq.symm ▸ contents⟩,trivial⟩,err,?_,?_⟩
  · intro ds proof
    obtain ⟨n,mem,reason⟩ := proof.2.2.2
    change cause n ∈ (readSource (file (paired x))).errors at reason
    rw [fileEq] at reason
    exact ⟨n,mem,reason⟩
  have hit : (((word forbidden).drop 83).take 5 == word "a = b") = true := by decide +kernel
  have made : sample.native a x = .done (artifact false (unresolved (word forbidden))) := by
    change generate x = _
    simp [generate,bad,hit,mode]
  rw [made]
  refine ⟨⟨rfl,rfl⟩,?_⟩
  intro ok
  obtain ⟨code,k⟩ := (imageAccepted contract _ _).mp ok
  change readOutput tag (unresolved (word forbidden)) = some code at k
  rw [badOutput] at k
  contradiction

theorem checked : CheckedDelivery contract.raw sample :=
  includeDeferred rfl complete deferred

def request (cmd : String) (raw : Bytes) : Input where
  cwd := "."
  argv := [cmd,"quad.thor"]
  overlays := [⟨".","quad.thor",raw⟩]
  stdin := []
  source _ := none

theorem both (a : Attempt) (s : Shared) :
    let good := request "check" (word source)
    let error := request "check" (word forbidden)
    let emit := request "transpile" (word forbidden)
    (sample.admitted a good ∧ sample.thor.valid a.platform good ∧
      sample.thor.permits a.platform good (.start [] s)) ∧
    (sample.admitted a error ∧ sample.thor.rejects a.platform error) ∧
    sample.admitted a emit ∧ contract.raw.rejects a.platform emit ∧
    sample.native a emit = .done (artifact false (unresolved (word forbidden))) := by
  have accepted : readSource (word source) = .accepts (application slots) := applicationAgreement.1
  refine ⟨⟨⟨⟨.inl rfl,.inl rfl⟩,trivial⟩,?_,?_⟩,
    ⟨⟨⟨.inl rfl,.inr rfl⟩,trivial⟩,by simp [generation,request],?_⟩,⟨⟨.inr rfl,.inr rfl⟩,trivial⟩,?_,?_⟩
  · change (readSource (word source)).accepted
    rw [accepted]; trivial
  · exact ⟨_,accepted,_,rfl⟩
  · change (readSource (word forbidden)).errors ≠ []
    rw [rejectsRewrite]; simp [Reading.errors]
  · change (readSource (word forbidden)).errors ≠ []
    rw [rejectsRewrite]; simp [Reading.errors]
  · rfl

theorem wrongOffset (a : Attempt) :
    ¬sample.thor.diagnoses a.platform (request "check" (word forbidden))
      [{diagnostic with primary := original 48 49}] := by
  rintro ⟨_,eq⟩
  change _ = (readSource (word forbidden)).errors at eq
  rw [rejectsRewrite] at eq
  simp [Reading.errors,cause,diagnostic,writeError,original] at eq

end Production.Calibration
