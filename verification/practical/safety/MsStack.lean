import MsInstall

namespace Practical.Memory.Stack
open PartC Production Production.Standard
open Production.Standard.General hiding origin
open History Safety Flow History.SourcePlace.Calls.Replay
open Practical.Cleanup Program Publication Practical.Calls Practical.CheckedFn
set_option autoImplicit false

-- An instruction group either exits this frame or suspends it at a call.
-- Its continuation can itself call. Specializations are full Callee keys.
structure Call where
  use : Graph.Use
  inputs : List Place
  dest : Publication.Path → Place
  resume : Nat

structure Block where
  code : Cmd
  target : Option Call := none
  copy : Bool := false

structure Source where
  family : Callee → Option Nat
  block : Callee → Nat → Nat → Block

-- Debt is ghost state. Neither instruction selection nor the execution
-- of a command can consult it.
structure Frame where
  key : Callee
  arg : Activation.Input
  pc : Nat
  heap : Heap
  store : Program.Store
  debt : Pure.Ledger

def entry (key : Callee) (x : Activation.Input) : Frame :=
  ⟨key,x,0,x.heap,Activation.store x.args,[]⟩

abbrev Point := Config machine
def start (f : Frame) (b : Block) := beginAt f.heap f.store b.code
def policy (f : Frame) (b : Block) := plan f.arg.heap b.copy
def state (q : Point) := (show Program.State from q.2).data
def parameters (a : Call) (q : Point) : Option Activation.Input :=
  (a.inputs.mapM (fetch (state q))).map fun vs => ⟨q.1,vs⟩

def caller (f : Frame) (a : Call) (q : Point) (ds : Pure.Ledger) : Resume.Caller :=
  ⟨f.arg.heap,ds,state q,a.dest,.skip,0,false⟩

def back (f : Frame) (a : Call) (q : Point) (ds : Pure.Ledger) (out : Proposal) : Frame :=
  let k := caller f a q ds
  ⟨f.key,f.arg,a.resume,out.caller,Install.slots k out,Install.bills k out⟩

-- A run sees all source choices. Neither successful checking nor access
-- legality is a premise. The actual publication is recomputed by the
-- source plan. Falling off a call block and explicitly returning differ.
structure Finish (s : Source) (f : Frame) (b : Block)
    (xs : Safety.Trace) (q : Point) (vs : List Value) : Prop where
  chosen : ∃ i, s.block f.key f.pc i = b
  ran : Segment.Raw (policy f b) (start f b) xs q
  done : ∃ i, perform machine q.1 (machine.next q.2 i) = .inl (.returned vs)

structure Pause (s : Source) (f : Frame) (a : Call) (q : Point)
    (xs : Safety.Trace) (x : Activation.Input) (key : Callee) : Prop where
  cut : ∃ b vs, Finish s f b xs q vs ∧ b.target = some a
  bound : parameters a q = some x
  selected : Targets.Eval a.use.env a.use.expr (some key)

def balance (f : Frame) (xs : Safety.Trace) := (ledger f.arg.heap f.debt xs).getD []

inductive Returns (s : Source) : Frame → Safety.Trace → Proposal → Prop
  | leave {f b xs q vs out} : Finish s f b xs q vs → b.target = none →
      (policy f b).output q vs = some out → Returns s f xs out
  | invoke {f a q xs x k child out middle rest} : Pause s f a q xs x k →
      Returns s (entry k x) middle child →
      Returns s (back f a q (balance f xs) child) rest out → Returns s f (xs ++ rest) out

inductive Visit (s : Source) : Frame → Point → Prop
  | localRun {f b xs q} : (∃ i, s.block f.key f.pc i = b) →
      Segment.Raw (policy f b) (start f b) xs q → Visit s f q
  | nested {f a q xs x k t} : Pause s f a q xs x k →
      Visit s (entry k x) t → Visit s f t
  | resumed {f a q xs x k child t middle} : Pause s f a q xs x k →
      Returns s (entry k x) middle child →
      Visit s (back f a q (balance f xs) child) t → Visit s f t

-- A certificate may propose an overapproximation of possible returned
-- values. Every actual return must pass it. Every permitted value must be
-- safe to resume. In particular a false postcondition cannot erase a path.
structure Certificate where
  region : Frame → Bool
  post : Callee → Activation.Input → Proposal → Bool
  fuel : Frame → Nat
  gate : Frame → Call → Point → Pure.Ledger → Callee → Activation.Input → Bool :=
    fun _ _ _ _ _ _ => true

def targetOK (s : Source) (cert : Certificate) (a : Call) (x : Activation.Input)
    (k : Callee) :=
  s.family k == some a.use.family && cert.region (entry k x)

def finishCheck (s : Source) (cert : Certificate) (f : Frame) (b : Block) :
    Segment.EndAt machine := fun q ds vs =>
  match b.target with
  | none => ((policy f b).output q vs).any fun out =>
      Publication.accepts f.arg.heap q.1 vs ds out && cert.post f.key f.arg out
  | some a => Splice.atCut q && vs.isEmpty && a.use.active && !Splice.knownNil a.use &&
      (parameters a q).any fun x => Targets.verify true a.use.guarded a.use.env a.use.expr
        (fun k => targetOK s cert a x k && cert.gate f a q ds k x)

def check (s : Source) (cert : Certificate) (f : Frame) (b : Block) :=
  Segment.run (policy f b) f.arg.heap (finishCheck s cert f b)
    (cert.fuel f) (start f b) f.debt

structure Closed (s : Source) (cert : Certificate) : Prop where
  localCheck : ∀ f, cert.region f → ∀ i, check s cert f (s.block f.key f.pc i)
  resume : ∀ f, cert.region f → ∀ a q xs x k, Pause s f a q xs x k →
    ∀ out, cert.post k x out →
    (out.links.map fun l => a.dest l.path).Nodup ∧ cert.region (back f a q (balance f xs) out)

variable {s : Source} {c : Certificate} {f : Frame} {b : Block} {a : Call}
    {q : Point} {xs : Safety.Trace} {vs : List Value} {x : Activation.Input} {k : Callee}
    {out : Proposal}

theorem reviewed (closed : Closed s c) (inside : c.region f)
    (chosen : ∃ i, s.block f.key f.pc i = b) : check s c f b := by
  obtain ⟨i,rfl⟩ := chosen
  exact closed.localCheck _ inside i

theorem accountWith (test : check s c f b)
    (ran : Finish s f b xs q vs) :
    ledger f.arg.heap f.debt xs = some (balance f xs) ∧
    finishCheck s c f b q (balance f xs) vs := by
  obtain ⟨_,done⟩ := ran.done
  obtain ⟨ds,paid,checked⟩ := Segment.returned test ran.ran done
  simp only [balance,paid,Option.getD_some]
  exact ⟨trivial,checked⟩

theorem dispatchWith (test : check s c f b)
    (ran : Finish s f b xs q vs) (site : b.target = some a) :
    Splice.atCut q ∧ vs = [] ∧ a.use.active ∧ Splice.knownNil a.use = false ∧
    ∃ arg, parameters a q = some arg ∧
      Targets.verify true a.use.guarded a.use.env a.use.expr
        (fun k => targetOK s c a arg k && c.gate f a q (balance f xs) k arg) := by
  have ends := (accountWith test ran).2
  simp only [finishCheck,site,Bool.and_eq_true,List.isEmpty_iff,
    Option.any_eq_true] at ends
  exact ⟨ends.1.1.1.1,ends.1.1.1.2,ends.1.1.2,by simpa using ends.1.2,ends.2⟩

theorem guarded (closed : Closed s c) (inside : c.region f)
    (ran : Finish s f b xs q vs) (site : b.target = some a)
    (nilChoice : Targets.Eval a.use.env a.use.expr none) : a.use.guarded := by
  obtain ⟨_,_,_,_,_,_,all⟩ := dispatchWith (reviewed closed inside ran.chosen) ran site
  exact Targets.nil all nilChoice

theorem child (closed : Closed s c) (inside : c.region f)
    (atCall : Pause s f a q xs x k) :
    s.family k = some a.use.family ∧ c.region (entry k x) ∧
    Functions.preserves f.arg.heap x.heap ∧
    Pure.Tracked f.arg.heap f.debt xs (balance f xs) := by
  obtain ⟨b,vs,ran,site⟩ := atCall.cut
  obtain ⟨_,_,_,_,arg,hit,all⟩ := dispatchWith (reviewed closed inside ran.chosen) ran site
  cases hit.symm.trans atCall.bound
  have decision := Targets.invoke all atCall.selected
  have accepts := (Bool.and_eq_true_iff.mp decision).1
  obtain ⟨family,yes⟩ := Bool.and_eq_true_iff.mp accepts
  have saved := (Segment.prefixSafe (reviewed closed inside ran.chosen) ran.ran).1
  obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp hit
  exact ⟨beq_iff_eq.mp family,yes,by rw [← eq]; exact saved,tracked (accountWith (reviewed closed inside ran.chosen) ran).1⟩

-- Each actual return, including a return through arbitrarily many nested
-- activations or back edges, is tied to a checked final publication.
def Paid (h : Heap) (out : Proposal) :=
  ∃ last values due, Publication.accepts h last values due out

theorem summary (closed : Closed s c) (ran : Returns s f xs out) (inside : c.region f) :
    c.post f.key f.arg out ∧ Paid f.arg.heap out := by
  induction ran with
  | @leave f b xs q vs out ran stop emitted =>
    have yes := (accountWith (reviewed closed inside ran.chosen) ran).2
    simp only [finishCheck,stop,emitted,Option.any_some,Bool.and_eq_true] at yes
    exact ⟨yes.2,_,_,_,yes.1⟩
  | invoke pause _ _ first last =>
    have answer := (first (child closed inside pause).2.1).1
    exact last (closed.resume _ inside _ _ _ _ _ pause _ answer).2

theorem safe (closed : Closed s c) (seen : Visit s f q) (inside : c.region f) :
    Whole.safe f.arg.heap q := by
  induction seen with
  | localRun which ran => exact Segment.prefixSafe (reviewed closed inside which) ran
  | nested pause _ ih =>
    obtain ⟨_,childOK,prior,_⟩ := child closed inside pause
    obtain ⟨frame,perms,endpoints⟩ := ih childOK
    refine ⟨Whole.frames prior frame,?_,endpoints⟩
    intro e hit
    obtain ⟨legal,current,privateStep⟩ := perms e hit
    exact ⟨legal,current,fun changes w access => Nat.le_trans prior.1 (privateStep changes w access)⟩
  | resumed pause result _ ih =>
    have answer := (summary closed result (child closed inside pause).2.1).1
    exact ih (closed.resume _ inside _ _ _ _ _ pause _ answer).2

end Practical.Memory.Stack
