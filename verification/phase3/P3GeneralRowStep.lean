import P3GeneralRowImages

/- Only compare the two cursor steps after reservation. Failure to
   reserve has no transfer. The first row changes the ticket, the
   second writes the header. Neither can be replaced by its endpoint. -/
namespace Production.Standard.General.History.Origins.Storage
open PartC Resolved.Core Transfer Lists
set_option autoImplicit false

def snapshot (s : Lists.State) := (s.heap,s.outer,s.block,s.rows)

theorem injective {s k} (eq : snapshot s = snapshot k) : s = k := by
  cases s; cases k; simp [snapshot] at eq; simp [eq]

def matchesStep (s : Lists.State) (w : Window) (k : Lists.State) : Bool :=
  decide ((attempt s w none).map (fun a => (a.1,snapshot a.2)) = some (true,snapshot k))

theorem exactStep {s w k} (ok : matchesStep s w k) : attempt s w none = some (true,k) := by
  unfold matchesStep at ok
  cases h : attempt s w none with
  | none => simp [h] at ok
  | some a =>
    simp [h] at ok
    exact congrArg some (Prod.ext ok.1 (injective ok.2))

def incoming (s : Lists.State) (w : Window) : Bool :=
  Flow.endable s.heap w && decide (w.size % 8 = 0 ∧ w.size < 2^63 ∧ s.need < 2^63) &&
  s.outer.all (fun b => decide (¬sameAllocation w.base b.base)) &&
  s.rows.all (fun u => decide (¬sameAllocation u.base w.base))

theorem admissible {s w} (ok : incoming s w) :
    Incoming s.heap s.outer s.rows w ∧ Allowed s none := by
  simp [incoming,Flow.endableIff] at ok
  obtain ⟨⟨⟨full,width,fit,limit⟩,apart⟩,sep⟩ := ok
  refine ⟨⟨full,width,fit,?_,?_⟩,limit,by simp⟩
  · intro b eq same
    rw [eq] at apart
    simp [same.1,same.2] at apart
  · intro u mem same
    have ne := sep u mem
    simp [same.1,same.2] at ne

def present (h : Heap) (block : Window) (xs : List Window) : Option Lists.State := do
  let v ← load h block xs
  return ⟨h,some block,v,xs⟩

theorem physicalState {h block xs s} (ok : present h block xs = some s) :
    s.valid ∧ s.heap = h ∧ s.outer = some block ∧ s.rows = xs := by
  obtain ⟨v,read,rest⟩ := Option.bind_eq_some_iff.mp ok
  cases rest
  exact ⟨loaded read,rfl,rfl,rfl⟩

def placed (r u : Row) (block w : Window) (xs : List Window) (next : Window) : Option Unit := do
  let s ← present r.before block xs
  let k ← present u.after block (xs ++ [next])
  guard (incoming s w)
  guard (matchesStep s w k)

theorem preserved {r u block w xs next} (ok : placed r u block w xs next = some ()) :
    ∃ s k, present r.before block xs = some s ∧
      present u.after block (xs ++ [next]) = some k ∧
      attempt s w none = some (true,k) ∧ Accepted s w k := by
  obtain ⟨s,entry,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨k,exit,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,good,hit⟩ := Option.bind_eq_some_iff.mp rest
  simp [guard,failure] at good hit
  have proof := admissible good
  have run := exactStep hit
  exact ⟨s,k,entry,exit,run,transition (physicalState entry).1 proof.1 proof.2 run⟩

end Production.Standard.General.History.Origins.Storage
