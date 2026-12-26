import P3GeneralContractProofs
import P3GeneralRowOwners

namespace Production.Standard.General.Reference.Surface.Ownership.Batch
open PartC Control Resolved.Core Contracts Contracts.Rows
set_option autoImplicit false

theorem allHelpers {hs : Caller.Helpers} (clean : review hs = .ok ()) :
    ∀ f ∈ hs, Contracts.Rows.audit f.2 = some [] := by
  induction hs with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨name,p⟩
    cases eq : Contracts.Rows.audit p with
    | none => simp [review,eq,obtain?,outside,Bind.bind,Except.bind] at clean
    | some causes =>
      cases causes with
      | cons c cs => simp [review,eq,obtain?,Bind.bind,Except.bind] at clean
      | nil =>
        have rest : review tl = .ok () := by
          simpa [review,eq,obtain?,Bind.bind,Except.bind] using clean
        intro f m
        rcases List.mem_cons.mp m with rfl|later
        · exact eq
        · exact ih rest f later

-- A successful source check supplies completed caller paths as well
-- as every helper exit. The list cannot be empty by vacuity.
theorem allCallers {h env frames} (hit : checkedCaller h env = .ok frames) :
    frames ≠ [] ∧ ∀ t ∈ frames, t.pending = [] := by
  unfold checkedCaller at hit
  simp only [Bind.bind,Except.bind] at hit
  split at hit <;> try contradiction
  split at hit <;> try contradiction
  rename_i xs _
  by_cases ready : (!xs.isEmpty && xs.all (·.pending.isEmpty)) = true
  · simp [Contracts.require,ready] at hit
    cases hit
    simpa [List.all_eq_true] using ready
  · simp [Contracts.require,ready,outside] at hit

theorem verified {hs ds} (good : accepts hs ds = true) :
    ∃ u frames, project hs ds = some u ∧
      (∀ f ∈ u.helpers, Contracts.Rows.audit f.2 = some []) ∧
      checkedCaller u.root u.helpers = .ok frames ∧
      frames ≠ [] ∧ ∀ t ∈ frames, t.pending = [] := by
  cases hit : project hs ds with
  | none => simp [accepts,hit] at good
  | some u =>
    cases aud : review u.helpers with
    | error e => simp [accepts,hit,audit,aud,Bind.bind,Except.bind,Except.toOption] at good
    | ok x =>
      cases caller : checkedCaller u.root u.helpers with
      | error e => simp [accepts,hit,audit,aud,caller,Bind.bind,Except.bind,Except.toOption] at good
      | ok frames => exact ⟨u,frames,rfl,allHelpers aud,caller,allCallers caller⟩

theorem sourced {hs ds u k h}
    (found : project hs ds = some u) (member : (k,h) ∈ hs) (other : k ≠ "main") :
    ∃ p, (k,p) ∈ u.helpers ∧ helper h = some p := by
  unfold project at found
  iterate 4 obtain ⟨_,_,found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_,decls,found⟩ := Option.bind_eq_some_iff.mp found
  cases found
  obtain ⟨y,present,built⟩ := mapped decls (List.mem_filter.mpr ⟨member,by simp [other]⟩)
  obtain ⟨p,resolved,last⟩ := Option.bind_eq_some_iff.mp built
  cases last
  exact ⟨p,present,resolved⟩

theorem declaration {h p} (ok : helper h = some p) :
    ∃ a s, h.contract = some a ∧ environment h = some p.env ∧
      Contracts.resolve ⟨p.env.storage,[],p.env.returning⟩ a.terms = some s ∧
      s.demands = p.obligations ∧
      Contracts.Rows.body h.weight p.env (lines h.body) = some p.code ∧
      ∀ d ∈ p.obligations, d.input.shape = .rows ∧ d.destination = none ∧
        (d.clause.kind = .drain ∨ d.clause.kind = .consume) := by
  unfold helper at ok
  obtain ⟨a,attr,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨e,env,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨s,clauses,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,kind,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨code,parsed,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  refine ⟨a,s,attr,env,clauses,rfl,parsed,?_⟩
  simp [guard,failure,List.all_eq_true,and_assoc] at kind
  intro d m
  obtain ⟨shape,dest,mode⟩ := kind.2 d m
  refine ⟨shape,dest,?_⟩
  by_cases isDrain : d.clause.kind = .drain
  · exact .inl isDrain
  · exact .inr (mode isDrain)

theorem fromSource {host input ds root raw hs}
    (ok : elaborate host input = some (ds,root))
    (rows : table host input = some raw)
    (chosen : callingConvention host.host raw = some hs)
    (need : required hs = true) (sel : selected hs = true) :
    accepts hs ds = true := by
  obtain ⟨_,_,read,conv,_,_,_,check⟩ := admitted ok
  rw [rows] at read
  cases read
  rw [chosen] at conv
  cases conv
  simpa [sel] using check need

-- This includes uncalled procedures. The projection reads the demand
-- and computes all exits. Neither a caller premise certifying the helper
-- nor an assumed list of events is an input to this theorem.
theorem checkedHelper {hs ds k h}
    (ok : accepts hs ds = true) (member : (k,h) ∈ hs) (other : k ≠ "main") :
    ∃ u p a s, project hs ds = some u ∧ (k,p) ∈ u.helpers ∧
      h.contract = some a ∧ environment h = some p.env ∧
      Contracts.resolve ⟨p.env.storage,[],p.env.returning⟩ a.terms = some s ∧
      Contracts.Rows.body h.weight p.env (lines h.body) = some p.code ∧
      ∀ d ∈ s.demands, ∀ paths, exits p = some paths → ∀ x ∈ paths,
        Contracts.Rows.Checked p x d ∧ d.destination = none ∧
        (d.clause.kind = .drain ∨ d.clause.kind = .consume) := by
  obtain ⟨u,_,proj,all,_⟩ := verified ok
  obtain ⟨p,mem,hit⟩ := sourced proj member other
  obtain ⟨a,s,attr,env,resolved,demands,code,modes⟩ := declaration hit
  refine ⟨u,p,a,s,proj,mem,attr,env,resolved,code,?_⟩
  intro d m paths ran x take
  rw [demands] at m
  exact ⟨⟨all (k,p) mem,m,paths,ran,take⟩,(modes d m).2⟩

-- Check the precise effect of either row clause. Ownership comes from
-- the current headers. On an inactive conditional consume, nothing is
-- retired. A drain retains the outer generation, a consume releases it last.
def releases (d : Contracts.Demand) (x : Contracts.Rows.Path) (outer : Window) (rows : List Window) :=
  if d.clause.kind == .drain then rows
  else if d.active (outcome x) then rows ++ [outer] else []

theorem surviving {p x d heap outer rows}
    (checked : Contracts.Rows.Checked p x d)
    (absent : d.destination = none)
    (kind : d.clause.kind = .drain ∨ d.clause.kind = .consume)
    (seen : Nested.owners heap outer = some rows) :
    let final := applyTable heap outer rows (x.actions d.input.binder)
    (cleanupPlan x d.input.binder outer rows).map Prod.snd = releases d x outer rows ∧
      ∀ r, live final.shared r ↔ live heap.shared r ∧
        ∀ row ∈ releases d x outer rows, ¬sameAllocation row.base r := by
  have plan := checkedPlan checked (Nested.ownersIff.mp seen).2 kind absent
  have log : (cleanupPlan x d.input.binder outer rows).map Prod.snd = releases d x outer rows := by
    rw [projection]
    have agrees := checked.agrees
    rcases kind with drain|consume
    · simp [correct,drain,absent] at agrees
      simp [agrees.2,Contracts.Rows.payload,releases,drain]
    · simp [correct,consume,absent] at agrees
      rw [agrees.2]
      cases b : d.active (outcome x) <;> simp [releases,consume,b,Contracts.Rows.payload]
  rw [log] at plan
  exact ⟨log,Containers.remaining plan⟩

end Production.Standard.General.Reference.Surface.Ownership.Batch
