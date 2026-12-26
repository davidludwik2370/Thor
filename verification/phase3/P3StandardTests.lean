import P3Transfer

/- Independent negative tests. Each conclusion rules out *all* proof
   witnesses. A missing case in the model cannot narrow the standard. -/
namespace Production.Standard
open PartC
set_option autoImplicit false
variable {book : Book} {t : Tools} {s : Origins.Specification}
variable {a : Attempt} {x : Input} {p : Platform} {opt : Options} {b : Behavior}

theorem warningIsNotError (expected : book p x = some (opt,.valid b))
    {c cs} (mistake : Origins.classify s.thor p x = .rejects c cs) :
    ¬ Adequate book s := by
  intro proof
  obtain ⟨_,ok,_⟩ := proof.valid _ _ _ _ expected
  rw [mistake] at ok
  contradiction

theorem missingProgram (expected : book p x = some (opt,.valid b))
    (lost : ¬s.resources p x ∨ Origins.classify s.thor p x = .outside) :
    ¬ Adequate book s := by
  intro proof
  rcases lost with off | incomplete
  · exact off (proof.includes expected)
  · obtain ⟨_,ok,_⟩ := proof.valid _ _ _ _ expected
    rw [incomplete] at ok
    contradiction

theorem wrongSettings {d} (expected : book p x = some (opt,d))
    (lost : Origins.configuration s.thor p x ≠ some opt) : ¬ Adequate book s :=
  fun h => lost (h.settings _ _ _ _ expected)

theorem changedDiagnostic {c cs} (expected : book p x = some (opt,.invalid c cs))
    (lost : (Origins.classify s.thor p x).errors ≠ c::cs) : ¬ Adequate book s := by
  intro h
  apply lost
  rw [h.invalid _ _ _ _ _ expected]
  rfl

theorem cannotSilence {src i o} (permit : b.permits i)
    (requires : b.must i o) (erased : ¬src.requiredChoices i o) :
    ¬ describes b src :=
  fun h => erased ((h.2.2.2.1 i permit o).mp requires)

theorem cannotWeaken {src i o} (permit : b.permits i)
    (forbidden : ¬b.may i o) (ran : Program.behavior src i o) : ¬ describes b src :=
  fun h => forbidden ((h.2.2.1 i permit o).mpr ran)

theorem cannotDropCall {src i} (permit : b.permits i)
    (lost : ¬Program.accepts src i) : ¬ describes b src :=
  fun h => lost ((h.2.1 i).mp permit)

theorem wrongHostTrace {y dst} (bad : ¬b.host y.hostTrace) : ¬Preserved b dst y :=
  fun h => bad h.host

theorem deterministic {dst y i o} (ok : Preserved b dst y) (permit : b.permits i)
    (only : ∀ z, b.may i z → z = o) :
    ∀ z, translated y (dst.behavior i) z ↔ z = o := by
  intro z
  constructor
  · rintro ⟨obs,run,rfl⟩
    exact only _ (ok.safety i permit obs run)
  · rintro rfl
    obtain ⟨obs,run⟩ := ok.progress i permit
    exact ⟨obs,run,only _ (ok.safety i permit obs run)⟩

theorem bytesUnique {disk : Tree} {xs ys : Tree}
    (same : xs.map Prod.fst = ys.map Prod.fst)
    (left : ∀ k bs, (k,bs) ∈ xs → disk.lookup k = some bs)
    (right : ∀ k bs, (k,bs) ∈ ys → disk.lookup k = some bs) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons first rest ih =>
    cases ys with
    | nil => contradiction
    | cons other tail =>
      obtain ⟨k,u⟩ := first
      obtain ⟨l,v⟩ := other
      obtain ⟨rfl,keys⟩ := List.cons.inj same
      have eq := Option.some.inj ((left _ _ List.mem_cons_self).symm.trans
        (right _ _ List.mem_cons_self))
      cases eq
      exact congrArg (_ :: ·) (ih keys (fun a c h => left a c (List.mem_cons_of_mem _ h))
        (fun a c h => right a c (List.mem_cons_of_mem _ h)))

theorem directUnique {y z one two}
    (first : Direct t a x opt y one) (second : Direct t a x opt z two) : one = two := by
  obtain ⟨r,xs,c,seen,_,files,call,_,_,result⟩ := first
  obtain ⟨r',ys,c',seen',_,files',call',_,_,result'⟩ := second
  cases Statement.uniqueReceipt t.processor seen seen'
  cases bytesUnique (files.2.1.trans files'.2.1.symm) files.2.2 files'.2.2
  cases Option.some.inj (call.symm.trans call')
  exact Option.some.inj (result.symm.trans result')

-- Even a perfectly successful retry, a different set of paths on a
-- second run, or new operational rules cannot hide a native rejection.
theorem validRejected {y} (fair : Schedule.Fair a.choices)
    (expected : book a.platform x = some (opt,.valid b)) (gen : generation x)
    (failed : Direct t a x opt y none) : ¬ Obligations book t := by
  apply impossible
  intro claim
  obtain ⟨_,_,_,_,fromDisk,_⟩ := claim.valid a x opt b fair expected
  cases directUnique failed (fromDisk gen).2

theorem emptyBook (nothing : ∀ q i, book q i = none) : ¬ Obligations book t := by
  apply impossible
  intro claim
  obtain ⟨q,i,_,_,_,_,existsValid,_⟩ := claim.warning
  rw [nothing] at existsValid
  contradiction

-- The disk example depends on no candidate model, resolution route or
-- hypothesized acceptance by the compiler. Both path policies are covered.
theorem warningRejected {r y file cmd} (fair : Schedule.Fair a.choices)
    (expected : book a.platform x = some (opt,.valid b))
    (input : Witness.plain "unused_block.thor" Witness.unused x)
    (observed : Native.ObservedFiles t.processor a x y r) (single : r.entry = .file file)
    (settings : y.settings = r.entry.prefix ++ opt.encode)
    (sameBytes : r.disk file = some (ThorFrontResolve.spelling Witness.unused))
    (called : ThorShipReads.run (Surface.contents r.visible)
      (Odin.direct t.paths a.platform (.file file) opt) = some cmd)
    (tool : cmd.1 = opt.tool) (noExtras : cmd.2.2 = [])
    (rejection : ThorShipReads.run (Surface.contents r.visible)
        (t.odin a.platform x.cwd cmd [(file,ThorFrontResolve.spelling Witness.unused)]) = some none) :
    ¬Obligations book t := by
  apply validRejected (y := y) fair expected (Witness.raw input).1
  refine ⟨r,[(file,ThorFrontResolve.spelling Witness.unused)],cmd,observed,settings,?_,?_,tool,noExtras,rejection⟩
  · rw [single]
    refine ⟨List.cons_ne_nil _ _,rfl,?_⟩
    intro k bs member
    cases List.mem_singleton.mp member
    exact sameBytes
  · rw [single]
    exact called

end Production.Standard

namespace Production.Standard.Literal
open PartC Eval
set_option autoImplicit false

theorem warningSource : source (.whenTrue (.localInt .inferred 1)) = Witness.unused := by
  rw [Witness.ordinaryWarning]
  decide +kernel

example : source (.branch false (.localInt .fixedInt 9) (.localInt .explicitInt 0)) =
    "package main\nmain :: proc() { if false { value : int > 9 } else { value : int = 0 } }\n" :=
  by decide +kernel

-- A local integer binding creates no caller-visible storage. Evaluate
-- the literal before dropping the local. No hidden compile-time job is
-- necessary to make the program valid.
def interpret (encode : Fin 10 → Value) : Block → Code
  | .localInt _ d => seq (pureValues [encode d]) nop
  | .whenTrue inner => decideArm (fun _ => true) nop (interpret encode inner) nop
  | .branch flag left right =>
    decideArm (fun _ => flag) nop (interpret encode left) (interpret encode right)

theorem silent (table h encode b) :
    RunsTo table (interpret encode b) h [] (.normal []) h := by
  induction b with
  | localInt k d =>
    exact bindRun (valueRun table h [encode d]) (b := fun _ => nop) (valueRun table h [])
  | whenTrue b ih =>
    apply bindRun (valueRun table h [])
    exact ih
  | branch flag a b ha hb =>
    cases flag
    · exact skips (valueRun table h []) rfl hb
    · apply bindRun (valueRun table h [])
      exact ha

theorem returns (table encode b heap) :
    Observed (motion table) ⟨heap,interpret encode b,[]⟩
      (.finite [] (.returned []) heap.shared) :=
  ⟨_,silent table heap encode b [],0,rfl⟩

-- A proof cannot move a warning to the mandatory-error case, label
-- it out of scope, or invent a divergent job to exclude the request.
theorem ready {s : Origins.Specification} {book p x b}
    (agree : Adequate book s) (req : Request s.equipment p x b) :
    s.resources p x ∧ ∃ src, Origins.classify s.thor p x = .accepts src ∧
      src.accepts start ∧ (∀ es, src.hostEffects es → es = []) ∧
      (∀ o, src.behavior start o → o = result) := by
  obtain ⟨opts,code,valid,expected⟩ := agree.literals p x b req
  obtain ⟨allowed,host,det⟩ := expected.basic
  obtain ⟨src,read,same⟩ := agree.valid _ _ _ _ valid
  exact ⟨agree.includes valid,src,read,(same.2.1 _).mp allowed,
    fun es seen => host es ((same.2.2.2.2 es).mpr seen),
    fun o run => det o ((same.2.2.1 _ allowed o).mpr run)⟩

theorem directFailure {t : Tools} {a : Attempt} {x b y book opt input}
    (fair : Schedule.Fair a.choices) (gen : generation x)
    (req : Request t.equipment a.platform x b)
    (selected : ThorShipReads.run (Physical.effective x)
      (Origins.prepare a.platform (Origins.request x)) = some input)
    (settings : opt = input.settings a.platform)
    (bad : Direct t a x opt y none) : ¬Obligations book t := by
  rintro h
  obtain ⟨rules,agree,proof⟩ := h
  obtain ⟨opts,code,valid,_⟩ := agree.literals a.platform x b req
  obtain ⟨other,prepared,_,_,options,_⟩ :=
    Statement.receipt (s := t.spec rules) (agree.settings _ _ _ _ valid) rfl
  cases Option.some.inj (selected.symm.trans prepared)
  rw [← settings] at options
  cases options
  exact validRejected fair valid gen bad ⟨rules,agree,proof⟩

end Production.Standard.Literal
