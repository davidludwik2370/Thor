import CallBody
import CleanupCustody

namespace Practical.Calls.Resume
open PartC Production Production.Standard
open Production.Standard.General hiding origin
open History Safety Flow Practical.Cleanup Program Publication
set_option autoImplicit false

-- Caller obligations predate the call. The caller's lexical entry heap
-- stays fixed, but its continuation starts on the actual published heap.
structure Caller where
  entry : Heap
  pending : Pure.Ledger
  saved : Program.Store
  dest : Publication.Path → Place
  rest : Cmd
  fuel : Nat := 64
  copy : Bool := false

def load (k : Caller) (c : Proposal) :=
  c.links.foldl (fun s l =>
    let w := l.sent.published
    put s (k.dest l.path) (issued w w.base.object)) k.saved

def resume (k : Caller) (c : Proposal) := beginAt c.caller (load k c) k.rest
def charges (k : Caller) (c : Proposal) : Pure.Ledger :=
  (c.links.map fun l => ⟨origin l.sent.published.base,source (k.dest l.path)⟩) ++ k.pending

def policy (k : Caller) := plan k.entry k.copy

def settle (k : Caller) (c : Proposal) :=
  decide (c.links.map (fun l => k.dest l.path)).Nodup &&
  Review.check (policy k) k.entry k.fuel (resume k c) (charges k c)

def follow (x : Activation.Input) (f : Activation.Code) (k : Caller) : Scan.Test machine :=
  {Activation.scan x f with result := fun q vs =>
    ((Activation.review x f).output q vs).any (settle k)}

def verify (x : Activation.Input) (f : Activation.Code) (k : Caller) (ban := false) :=
  Activation.accepts x ban f &&
    Scan.all (follow x f k) f.fuel (Activation.start x f)

variable {k : Caller} {x : Activation.Input} {f : Activation.Code}
    {c : Proposal} {q : Config machine} {ban : Bool}
    {xs : Safety.Trace} {i : Nat} {vs : List Value}

theorem resumed (ok : verify x f k ban)
    (ran : Safety.Recorded labels (Activation.start x f) xs q)
    (done : perform machine q.1 (machine.next q.2 i) = .inl (.returned vs)) :
    ∃ out, (Activation.review x f).output q vs = some out ∧
      Functions.ReturnFrame x.heap (deliver out) ∧
      Safety.correct labels (Activation.start x f) q xs vs (deliver out) ∧ settle k out := by
  obtain ⟨check,paths⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨out,chosen,frame,correct⟩ := Review.returned (Activation.checked check) ran done
  have pay := Scan.result (p := follow x f k) paths ran done
  change ((Activation.review x f).output q vs).any (settle k) = true at pay
  rw [chosen] at pay
  exact ⟨_,chosen,frame,correct,pay⟩

theorem retained (k : Caller) (c : Proposal) {d} (owed : d ∈ k.pending) :
    d ∈ charges k c := List.mem_append_right _ owed

theorem imported (k : Caller) (c : Proposal) {p r} {h}
    (paid : Inventory h vs (deliver c)) (hit : At c.caller c.results p r) :
    ∃ d ∈ charges k c, d.generation = origin r := by
  obtain ⟨d,inside,same,_⟩ := paid.target _ _ hit
  obtain ⟨l,ls,rfl⟩ := List.mem_map.mp inside
  exact ⟨_,List.mem_append_left _ (List.mem_map_of_mem ls),congrArg origin same⟩

theorem remaining (ok : settle k c)
    (ran : Safety.Recorded labels (resume k c) xs q)
    (done : perform machine q.1 (machine.next q.2 i) = .inl (.returned vs)) :
    ∃ final, (policy k).output q vs = some final ∧
      ∀ d ∈ charges k c, Spec.Custody.owed c.caller (xs.map Prod.fst)
        (Custody.escaping final) d.generation := by
  have check := (Bool.and_eq_true_iff.mp ok).2
  obtain ⟨_,_,tracked,passed⟩ := Review.activation check ran
  obtain ⟨final,found,proof⟩ := Review.exit passed done
  refine ⟨final,found,?_⟩
  intro d mem
  unfold Spec.Custody.owed
  have eq := (Agreement.chain (Safety.segment ran)).2
  change Agreement.finish c.caller (xs.map Prod.fst) = q.1 at eq
  rw [eq]
  exact Pure.Settlement.outstanding tracked (Custody.paid (last := q) (ready proof)) d mem

end Practical.Calls.Resume
