import OdinDelivery

namespace Production.Standard.Final.Binding.OdinReview
open Boundary Boundary.Contracts Boundary.OdinOps Provision Provision.Process
set_option autoImplicit false

-- Classify the requested use of a *successful* build. Do not decide
-- well-formedness, success, exact filenames, or how many files are written.
-- Unknown, repeated and platform-dependent mode flags have no rule here.
inductive Kind where
  | image
  | object
  deriving DecidableEq, Repr

def argument (f : String) : Bool :=
  ["-file","-debug","-disable-assert","-no-bounds-check","-use-single-module",
    "-use-separate-modules","-o:speed","-o:size","-o:none","-o:minimal"].contains f ||
  ["-out:","-collection:","-define:"].any fun key => f.startsWith key && key.length < f.length

def requested : List String → Option Kind
  | "build" :: root :: flags =>
    if root.isEmpty || root.startsWith "-" then none
    else match flags.filter (fun f => !argument f) with
      | [] | ["-build-mode:exe"] => some .image
      | ["-build-mode:obj"] | ["-build-mode:object"] => some .object
      | _ => none
  | _ => none

def conforms : Kind → Contracts.Output → Bool
  | .image,.executable _ | .object,.otherFile _ | _,.linkError => true
  | _,_ => false

-- Candidate rule for an external operation. No reference to a provider,
-- Thor program or desired outcome. The unit matters even if a report fails.
def ProductRule (o : Odin.Primitives) :=
  ∀ (j : Job) disk kind code out, requested j.command.2.1 = some kind →
    ThorShipReads.run disk (decision o j) = some (.accepted code out) →
    conforms kind out

theorem consistentOutput (k : Kind) (path : String) :
    conforms k (match k with | .image => .executable path | .object => .otherFile path) := by
  cases k <;> rfl

theorem requestKind {o} {j : Job} {disk kind code out req}
    (rule : ProductRule o) (mode : requested j.command.2.1 = some kind)
    (read : ThorShipReads.run disk (request o j) = some req)
    (seen : req.decision = .accepted code out) : conforms kind out := by
  rw [requests] at read
  cases h : ThorShipReads.run disk (decision o j) with
  | none => rw [h] at read; contradiction
  | some d =>
    rw [h] at read
    simp only [Option.bind_some,Option.map_eq_some_iff] at read
    obtain ⟨_,_,rfl⟩ := read
    change d = _ at seen
    exact rule j disk kind code out mode (h.trans (congrArg some seen))

-- In particular a file receipt for a requested image now yields the
-- existing progress and execution relation on those very bytes.
theorem delivered {o} {j : Job} {disk req host p r path}
    (rule : ProductRule o) (mode : requested j.command.2.1 = some .image)
    (read : ThorShipReads.run disk (request o j) = some req)
    (done : Completed host p j.command r req.decision) (file : observed r = some (some path)) :
    ∃ code image, req.decision = .accepted code (.executable path) ∧
      r.product j.command = some image ∧ Linked host p code image := by
  have same := (receiptOfCompleted done).symm.trans file
  cases seen : req.decision with
  | rejected => rw [seen] at same; contradiction
  | accepted code out =>
    have good := requestKind rule mode read seen
    rw [seen] at same done
    cases out with
    | linkError => contradiction
    | otherFile _ | checkOnly => contradiction
    | executable name =>
      simp only [receipt,Option.some.injEq] at same
      subst name
      obtain ⟨image,readFile,linked⟩ := done.2.2
      exact ⟨code,image,rfl,readFile,linked⟩

-- The receipt fixes the path or failure. One independent bit of
-- information suffices to recover the exact accepted output constructor.
theorem uniqueOutput {a b x y kind} (hx : conforms kind x) (hy : conforms kind y)
    (same : receipt (.accepted a x) = receipt (.accepted b y)) : x = y := by
  cases kind <;> cases x <;> cases y <;> simp_all [conforms,receipt]

theorem bothRead {o o' : Odin.Primitives} {j : Job} {disk kind a b x y req req'}
    (first : ProductRule o) (second : ProductRule o') (mode : requested j.command.2.1 = some kind)
    (r : ThorShipReads.run disk (request o j) = some req)
    (r' : ThorShipReads.run disk (request o' j) = some req')
    (s : req.decision = .accepted a x) (s' : req'.decision = .accepted b y)
    (same : receipt req.decision = receipt req'.decision) : x = y := by
  rw [s,s'] at same
  exact uniqueOutput (requestKind first mode r s) (requestKind second mode r' s') same

theorem excludesChange {o} {choose : Job → Bool} {j : Job} {disk c path}
    (mode : requested j.command.2.1 = some .image) (chosen : choose j = true)
    (decisionOk : ThorShipReads.run disk (decision o j) = some (.accepted c (.executable path))) :
    ¬ ProductRule (change o choose) := by
  intro rule
  have h := decisionMap o choose j disk
  rw [decisionOk] at h
  simp only [Option.map_some,revise,rename,chosen,executableBuild decisionOk,
    beq_self_eq_true,Bool.and_self,ite_true] at h
  exact Bool.false_ne_true (rule j disk .image c (.otherFile path) mode h)

end Production.Standard.Final.Binding.OdinReview
