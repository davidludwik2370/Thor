import P3GeneralRowCoverage

/- Interpret one named allocation through any finite history. Use a
   generation, not a spelling, to distinguish rebindings of a local.
   A transfer changes the ticket but carries the same obligation. -/
namespace Production.Standard.General.Pure.Settlement
open PartC History
set_option autoImplicit false

def affects (ref : Ref) (r : Row) : Prop :=
  match r.op with
  | some (.release w) | some (.relocate w) => ref = Production.origin w.base
  | _ => False

inductive Fate (returns : Ref → Prop) : Ref → List Row → Prop where
  | result {ref} : returns ref → Fate returns ref []
  | freed {r : Row} {w ref tail} : r.op = some (.release w) →
      ref = Production.origin w.base → Fate returns ref (r::tail)
  | later {r ref tail} : ¬affects ref r → Fate returns ref tail → Fate returns ref (r::tail)
  | moved {r : Row} {w ref tail} (fresh : Window) : r.op = some (.relocate w) →
      ref = Production.origin w.base → fresh.base.generation = r.before.next →
      fresh.owns r.after.shared → Fate returns (Production.origin fresh.base) tail →
      Fate returns ref (r::tail)

variable {d : Debt} {before after : Ledger} {names : Origins.Names}

def add (s : Ledger) (names : Origins.Names) :=
  names.foldl (fun xs (name,w) => step xs (.bind name w)) s

theorem keeps (owed : d ∈ before) : d ∈ add before names := by
  induction names generalizing before with
  | nil => exact owed
  | cons b _ ih => exact ih (rebound before d owed b.1 b.2)

theorem newName {entry r site w} (ok : changes entry r names before after)
    (bound : (site,w) ∈ names) :
    Debt.mk (Production.origin w.base) site ∈ after := by
  obtain ⟨present,initial,action,rfl⟩ := ok
  clear present action
  induction names generalizing initial with
  | nil => contradiction
  | cons b xs ih =>
    rcases List.mem_cons.mp bound with same | later
    · subst b
      exact keeps (names := xs) (before := step initial (.bind site w)) (.head _)
    · exact ih later (step initial (.bind b.1 b.2))

theorem follows {entry r tail} {returns : Ref → Prop} (ok : changes entry r names before after)
    (owed : d ∈ before)
    (later : ∀ a ∈ after, Fate returns a.generation tail) :
    Fate returns d.generation (r::tail) := by
  obtain ⟨_,current,change,rfl⟩ := ok
  have next : ∀ a ∈ current, Fate returns a.generation tail :=
    fun a inside => later a (keeps inside)
  split at change
  · rename_i w action
    subst current
    by_cases same : d.generation = Production.origin w.base
    · exact .freed action same
    exact .later (by simp [affects,action,same]) (next d (discharge.mpr ⟨owed,same⟩))
  · rename_i w action
    obtain ⟨fresh,issued,live,rfl⟩ := change
    by_cases same : d.generation = Production.origin w.base
    · exact .moved fresh action same issued live (next _ (carried owed same fresh))
    refine .later (by simp [affects,action,same]) (next d ?_)
    exact List.mem_map.mpr ⟨d,owed,by simp [same]⟩
  · rename_i other
    subst current
    apply Fate.later _ (next d owed)
    unfold affects
    split <;> simp_all

end Production.Standard.General.Pure.Settlement
