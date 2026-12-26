import P3Transfer
import ThorScalarExecution

/- An independent family of source judgments, before any candidate
   frontend, source execution, tool response or proof witness is chosen.
   Each covered slice overrides the still-unwritten part of the reference.
   An unrecognized request goes to the rest unchanged, never to "invalid". -/
namespace Production.Standard.Reference
open PartC ThorScalar
set_option autoImplicit false

-- Keep the original octets. Converting a Nat to UInt8 alone would
-- identify malformed bytes and legal ASCII spellings.
def parse (raw : ThorInput.Bytes) : Option File := do
  let bytes := raw.map Nat.toUInt8
  guard (bytes.map UInt8.toNat = raw)
  ThorScalar.read .thor false bytes

def bytes (f : File) := (text .thor false f).map UInt8.toNat

theorem parseIff {raw f} : parse raw = some f ↔ admissible false f ∧ bytes f = raw := by
  have inverse (xs : Bytes) : (xs.map UInt8.toNat).map Nat.toUInt8 = xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih]
  constructor
  · intro ok
    unfold parse at ok
    by_cases eq : (raw.map Nat.toUInt8).map UInt8.toNat = raw
    · have h : ThorScalar.read .thor false (raw.map Nat.toUInt8) = some f := by
        simpa [eq,guard] using ok
      obtain ⟨good,read⟩ := exact_read.mp h
      exact ⟨good,by rw [bytes,read,eq]⟩
    · simp only [guard,ite_eq_right eq] at ok; contradiction
  · rintro ⟨ok,rfl⟩
    have read : ThorScalar.read .thor false (text .thor false f) = some f :=
      exact_read.mpr ⟨ok,rfl⟩
    simp [parse,bytes,inverse,guard,read]

def spelling (name : Bytes) := String.ofList (name.map fun b => Char.ofNat b.toNat)

def expression (f : File) (arg : BitVec 64) :=
  BitVec.ofNat 64 (f.steps.foldl (fun n a => ThorScalarExecution.sourceOp 64 a n) arg.toNat)

-- Every immutable initializer is evaluated once in order. The source
-- uses mathematical arithmetic. The target reads actual named slots.
theorem slots {f raw} (read : parse raw = some f) (arg : BitVec 64) :
    ThorScalarExecution.run [(f.param,arg)] f.param f.steps =
      some (expression f arg, f.steps.map Step.localName) ∧
    (f.steps.map Step.localName).Nodup := by
  have good := (Bool.and_eq_true_iff.mp (parseIff.mp read).1).2
  have entry : [(f.param,arg)].lookup f.param = some arg := by simp
  obtain ⟨result,ran,same⟩ := ThorScalarExecution.chain (by decide : 32 ≤ 64) good entry
  have claim : expression f arg = result := by simp [expression,← same]
  exact ⟨by rw [claim,ran], (ThorScalarExecution.fresh good).1⟩

-- The admitted package has an empty main. Invoking the scalar helper
-- through a package interface returns an int and leaves client memory
-- unchanged. There is no assumption that a compiler actually accepts it.
def expected (f : File) : Context → Option Observation
  | .start _ s => some (.finite [] (.returned []) s)
  | .invoke symbol [x] s =>
    if symbol = spelling f.symbol ∧ x.ty = "int" ∧ x.bits.length = 8 ∧
        x.references = [] ∧ x.bits.all (· < 256) then
      some (.finite [] (.returned [Pilot.encode (expression f (Pilot.decode x))]) s)
    else none
  | _ => none

def emptyMain : Vetting.Source where
  State := Unit
  initial _ := True
  heap _ := ⟨Literal.initial,1⟩
  step _ _ _ _ := False

theorem noAccess : Vetting.Safe emptyMain :=
  ⟨⟨(),trivial⟩,fun _ _ _ _ _ _ h => False.elim h⟩

def scalar (f : File) : Behavior where
  publicNames := ⟨["main"],[],[(spelling f.symbol,"proc",["int"],["int"]),("main","proc",[],[])],[]⟩
  permits i := (expected f i).isSome
  may i o := expected f i = some o
  must i o := expected f i = some o
  host es := es = []
  memory := emptyMain

theorem answerUnique {f i} (yes : (scalar f).permits i) :
    ∃ o, (scalar f).must i o ∧ ∀ other, (scalar f).may i other → other = o := by
  obtain ⟨o,hit⟩ := Option.isSome_iff_exists.mp yes
  exact ⟨o,hit,fun _ h => Option.some.inj (Eq.trans (Eq.symm h) hit)⟩

-- Host-native 64-bit integer width and little-endian argument layout.
-- No target override, alternate policy or conditional companion files.
def plain (p : Platform) (cmd : Argv.Command) : Bool :=
  ["amd64","arm64","aarch64"].contains p.host.2 && cmd.options.all (Client.presentation cmd.action) &&
    cmd.flags.isEmpty && [.build,.run,.vet,.check,.transpile].contains cmd.action

def readFile (p : Platform) (input : Origins.Prepared) : Option File := do
  guard (plain p input.command)
  let [e] := input.entries | none
  guard (e.name = "main.thor")
  parse e.raw

-- Scope.Entry uses a finite source store and installed tools. It asks
-- for no successful parse, compiled result, verdict or host termination.
def Applies (equipment : Scope.Equipment) (p : Platform) (x : Input)
    (input : Origins.Prepared) (f : File) :=
  Scope.Entry equipment p x input ∧ readFile p input = some f

theorem unique {env p x input f other g}
    (one : Applies env p x input f) (two : Applies env p x other g) :
    input = other ∧ f = g := by
  have eq := Option.some.inj (one.1.1.symm.trans two.1.1)
  cases eq
  exact ⟨rfl,Option.some.inj (one.2.symm.trans two.2)⟩

-- The fallback supplies *only* meanings outside the independently
-- recognized grammar. In particular no implementation witness can
-- declare its own incorrect output to be a new source behavior.
noncomputable def extend (env : Scope.Equipment) (rest : Book) : Book := by
  classical
  exact fun p x =>
    if h : ∃ z : Origins.Prepared × File, Applies env p x z.1 z.2 then
      some (h.choose.1.settings p, .valid (scalar h.choose.2))
    else rest p x

theorem fixed {env p x input f} (ok : Applies env p x input f) (rest : Book) :
    extend env rest p x = some (input.settings p,.valid (scalar f)) := by
  have h : ∃ z : Origins.Prepared × File, Applies env p x z.1 z.2 := ⟨(input,f),ok⟩
  unfold extend
  rw [dite_eq_left h]
  obtain ⟨a,b⟩ := unique h.choose_spec ok
  rw [a,b]

theorem elsewhere {env p x} (missing : ∀ input f, ¬Applies env p x input f) (rest : Book) :
    extend env rest p x = rest p x := by
  unfold extend
  exact dite_eq_right (fun ⟨_,h⟩ => missing _ _ h)

theorem idempotent (env rest) : extend env (extend env rest) = extend env rest := by
  funext p x
  by_cases h : ∃ z : Origins.Prepared × File, Applies env p x z.1 z.2
  · obtain ⟨z,h⟩ := h
    rw [fixed h,fixed h]
  · exact elsewhere (fun i f a => h ⟨(i,f),a⟩) _

-- The consequences below are conditional only on the *global* proof
-- and the physical request. There is no premise classifying this input
-- or reporting a successful translation.
variable {t : Tools} {rest : Book} {a : Attempt} {x : Input}
variable {input : Origins.Prepared} {f : File}

theorem allCalls (correct : Correct (extend t.equipment rest) t)
    (fair : Schedule.Fair a.choices) (raw : Applies t.equipment a.platform x input f) :
    ∃ (y : Target) (dst : Program), Native.evaluate t.processor Revision.sources a x = .done y ∧
      (generation x → Direct t a x (input.settings a.platform) y (some dst)) ∧
      (¬generation x → Checked t a x y dst) ∧
      y.hostTrace = [] ∧ ∀ i desired, expected f i = some desired →
        (∃ o, dst.behavior i o) ∧ ∀ o, dst.behavior i o → backMap y o = desired := by
  obtain ⟨y,dst,done,same,direct,checked⟩ := correct.valid a x _ _ fair (fixed raw rest)
  refine ⟨y,dst,done,fun g => (direct g).2,checked,same.host,?_⟩
  intro i desired needed
  have can : (scalar f).permits i := by
    change (expected _ _).isSome
    rw [needed]; rfl
  exact ⟨same.progress _ can,fun o ran =>
    Option.some.inj (Eq.trans (Eq.symm (same.safety i can o ran)) needed)⟩

def Empty (cpu : Native.Processor) (p : Platform) (image : Native.Binary) :=
  ∀ args state, ∃ o, cpu.execute p image (.start args state) o ∧
    ∀ actual, cpu.execute p image (.start args state) actual →
      actual = .finite [] (.returned []) state

theorem quiet {image y} (proof : Executable t a (scalar f) y image) :
    Empty t.processor a.platform image := by
  intro args state
  obtain ⟨⟨o,ran⟩,allowed,_⟩ := proof args state rfl
  refine ⟨o,ran,?_⟩
  intro actual h
  have eq : backMap y actual = .finite [] (.returned []) state :=
    (Option.some.inj (allowed actual h)).symm
  cases actual with
  | finite _ stop _ => cases stop <;> first | exact eq | simp [backMap] at eq
  | silent | infinite => contradiction

theorem builds (correct : Correct (extend t.equipment rest) t)
    (fair : Schedule.Fair a.choices) (raw : Applies t.equipment a.platform x input f)
    {c} (request : Client.Request x c .build) :
    ∃ y log image, Client.Exit t.processor a x (.done y) log 0 ∧
      log.published = [image] ∧ Empty t.processor a.platform image := by
  obtain ⟨y,_,log,_,_,_,_,exit,⟨rfl,_,_,_,image,_,out⟩,_,ok⟩ :=
    correct.build a x _ _ c fair (fixed raw rest) request
  exact ⟨y,log,image,exit,out,quiet (ok image (by rw [out]; simp))⟩

theorem runs (correct : Correct (extend t.equipment rest) t)
    (fair : Schedule.Fair a.choices) (raw : Applies t.equipment a.platform x input f)
    {c} (request : Client.Request x c .run) :
    ∃ y log child bin last out,
      Client.Exit t.processor a x (.done y) log 0 ∧ log.children = [child] ∧
      t.processor.build a.platform Revision.sources Native.buildArgs = some bin ∧
      Native.Prefix t.processor (t.processor.start (Native.initial Revision.sources a x bin))
        (Native.empty x) last log ∧ t.processor.step last = .exit 0 out ∧
      (∃ o, t.processor.execute a.platform child.image (Client.entry x c) o) ∧
      ∀ o, t.processor.execute a.platform child.image (Client.entry x c) o →
        t.processor.resume last child o (some 0) ∧
        ∀ n, t.processor.resume last child o n → n = some 0 := by
  obtain ⟨y,_,log,_,_,_,_,exit,⟨rfl,_,_,image,_,one⟩,_,ok⟩ :=
    correct.run a x _ _ c fair (fixed raw rest) request
  let child : Native.Spawn := ⟨image,x.cwd,c.arguments,x.stdin,true,true⟩
  obtain ⟨exe,bin,last,out,built,path,stop,wait⟩ := ok child (by rw [one]; exact List.mem_singleton_self _)

  obtain ⟨o,ran,only⟩ := quiet exe c.arguments ⟨[],[],[],[],[],x.stdin⟩
  refine ⟨y,log,_,bin,last,out,exit,one,built,path,stop,⟨o,ran⟩,?_⟩
  intro actual h
  obtain ⟨⟨n,got⟩,all⟩ := wait actual h
  have status : ∀ code, t.processor.resume last child actual code → code = some 0 := by
    intro code resumed
    have s := all code resumed
    rw [only actual h] at s
    exact s
  exact ⟨(status n got) ▸ got,status⟩

theorem vetDoesNotAccuse (correct : Correct (extend t.equipment rest) t)
    (fair : Schedule.Fair a.choices) (raw : Applies t.equipment a.platform x input f)
    {c} (request : Client.Request x c .vet) :
    ∃ y log r, Client.Exit t.processor a x (.done y) log 0 ∧ log.reports = [r] ∧
      (r.verdict = .safe ∨ (r.verdict = .undetermined ∧ 0 < r.gaps)) := by
  obtain ⟨y,_,log,n,_,_,_,exit,_,_,_,_,r,reported,ok,_⟩ :=
    correct.vet a x _ _ c fair (fixed raw rest) request
  unfold Vetting.Sound at ok
  cases v : r.verdict <;> rw [v] at ok
  · exact ⟨y,log,r,ok.1 ▸ exit,reported,.inl v⟩
  · exact (Vetting.incompatible noAccess ok.2).elim
  · exact ⟨y,log,r,ok.1 ▸ exit,reported,.inr ⟨v,ok.2.2⟩⟩

end Production.Standard.Reference
