import CallGraph
import P3GeneralDebtCalls
import P3GeneralRecorded

namespace Practical.Calls.Contracts
open PartC Production Production.Standard Production.Standard.General
open History Agreement History.SourcePlace.Calls.Replay
set_option autoImplicit false

-- Reconstruct the frame from two adjacent slices of the same execution.
-- Bind a conditional outcome to the observed return, including revision.
structure Ports where
  ins : List Argument
  outs : List (Production.Standard.Contracts.Component × Lifetime.AccessPath)
  flag : Option Outcome

def frame (ports : Ports) (before after : Heap) (body later : List Row) : Frame :=
  ⟨before,after,body,later,ports.flag,ports.ins,ports.outs⟩

structure Site where
  call : PartC.Site
  serial : Nat
  observed : Option Outcome

def same (site : Site) (f : Frame) :=
  f.flag == site.observed && f.flag.all fun o =>
    o.call == site.call && o.activation == site.serial && decide (o.result.life = .local site.serial)

def continuous (h : Heap) : List Row → Bool
  | [] => true
  | r::rs => r.before == h && Flow.passes h r.op && continuous r.after rs

theorem connectedAt {h rs} (ok : continuous h rs) : connected h rs := by
  induction rs generalizing h with
  | nil => trivial
  | cons r rs ih =>
    simp only [continuous,Bool.and_eq_true,beq_iff_eq] at ok
    exact ⟨ok.1.1,Flow.passesIff.mp ok.1.2,ih ok.2⟩

def accept (s : Production.Standard.Contracts.Summary) (site : Site) (f : Frame) :=
  (same site f && (f.body ++ f.later).all Recorded.identified) &&
  (continuous f.before f.body && finish f.before f.body == f.after &&
    continuous f.after f.later && Accounting.certified s f)

theorem holds {s site f} (ok : accept s site f) : Holds s f ∧ accounts s f [] := by
  simp only [accept,Bool.and_eq_true,beq_iff_eq,Accounting.certified] at ok
  obtain ⟨⟨_,identified⟩,⟨⟨first,done⟩,rest⟩,valid,closed⟩ := ok
  exact ⟨Accounting.semantic valid ⟨connectedAt first,done,connectedAt rest⟩
    (fun r mem => Recorded.authorizedRow (List.all_eq_true.mp identified r mem)),Accounting.paid closed⟩

variable {m : Flow.Machine} {paths : Resolve m} {q enter last : Flow.Config m}
    {xs ys : List Row} {ports : Ports} {s : Production.Standard.Contracts.Summary} {site : Site}

theorem recorded (first : Segment paths q xs enter) (rest : Segment paths enter ys last)
    (ok : accept s site (frame ports q.1 enter.1 xs ys)) :
    let f := frame ports q.1 enter.1 xs ys
    Holds s f ∧ accounts s f [] ∧ f.flag = site.observed ∧
      ∀ o, f.flag = some o → o.call = site.call ∧ o.activation = site.serial ∧
        o.result.life = .local site.serial := by
  simp only [accept,same,Bool.and_eq_true,beq_iff_eq,Accounting.certified] at ok
  obtain ⟨⟨⟨agree,auth⟩,identified⟩,_,valid,closed⟩ := ok
  have connected := chain first
  refine ⟨Accounting.semantic valid ⟨connected.1,connected.2,(chain rest).1⟩ ?_,
    Accounting.paid closed,agree,?_⟩
  · exact fun r mem => Recorded.authorizedRow (List.all_eq_true.mp identified r mem)
  · intro o flag
    rw [flag] at auth
    simpa [and_assoc] using auth

-- Exhaustive on the selected target expression. Lookup, contracts and
-- the continuation histories all depend on the same specialization.
structure Request where
  lookup : Callee → Option Production.Standard.Contracts.Summary
  call : PartC.Site
  serial : Nat
  before : Heap

structure Observed where
  target : Callee
  location : Site
  observed : Frame

def review (u : Graph.Use) (expected : Request) (records : Callee → Option Observed) :=
  Targets.verify u.active u.guarded u.env u.expr fun k =>
    (expected.lookup k).any fun s => (records k).any fun r =>
      r.target == k && r.location.call == expected.call &&
      r.location.serial == expected.serial && r.observed.before == expected.before &&
      accept s r.location r.observed

theorem actual {u expected records k}
    (ok : review u expected records) (active : u.active)
    (hit : Targets.Eval u.env u.expr (some k)) :
    ∃ s r, expected.lookup k = some s ∧ records k = some r ∧ r.target = k ∧
      r.location.call = expected.call ∧ r.location.serial = expected.serial ∧
      r.observed.before = expected.before ∧ accept s r.location r.observed := by
  unfold review at ok
  rw [active] at ok
  have yes := Targets.invoke ok hit
  cases lookup : expected.lookup k with
  | none => rw [lookup] at yes; contradiction
  | some s =>
    cases found : records k with
    | none => rw [lookup,Option.any,found] at yes; contradiction
    | some r =>
      simp only [lookup,found,Option.any,Bool.and_eq_true,beq_iff_eq,and_assoc] at yes
      exact ⟨s,r,rfl,rfl,yes⟩

end Practical.Calls.Contracts
