import P3Scope
import P3Interface
import P3Odin
import P3Input
import P3Fair

/- Keep the independent Thor judgment separate from the compiler walk.
   Both see the same input. A location in a file the judgment never
   read cannot explain its rejection. The command includes stdin and
   overlay keys. The effective world supplies file contents. -/
namespace Production.Origins
open PartC
open ThorShipReads (capture Trace)
open ThorInput (Bytes)
set_option autoImplicit false

-- The source laws consume independently derived syntax. An incomplete
-- view carries a position for diagnosing a malformed project. No claim
-- of validity can be discharged with that view alone. Statement.Full
-- requires a complete derivation for every accepted input.
abbrev Source := Platform → Prepared → Syntax.View → ThorShipReads.Task Reading

def job (s : Source) (p : Platform) (req : Request) (n : Nat) :=
  ThorShipReads.bind (prepare p req) fun src =>
    ThorShipReads.bind (Syntax.read p src n) fun view =>
      ThorShipReads.bind (s p src view) fun result => .done (src.settings p,result)

theorem grows (s p req i j) (le : i ≤ j) :
    Search.Below (job s p req i) (job s p req j) :=
  Search.after _ fun src => Search.before (Syntax.grows p src i j le) _

noncomputable def observe (s : Source) (p : Platform) (x : Input) :=
  Search.limit (Physical.effective x) (job s p (request x))

theorem finite {s p x result} : observe s p x = some result ↔
    ∃ n, capture (Physical.effective x) (job s p (request x) n) = some result :=
  Search.reaches (grows s p _)

theorem validLog {s p x result log} (ok : observe s p x = some (result,log)) :
    ThorShipReads.valid (Physical.effective x) log := by
  obtain ⟨_,used⟩ := finite.mp ok
  exact ThorShipReads.exactReads used

theorem readInput {s p x policy result log}
    (ok : observe s p x = some ((policy,result),log)) :
    ∃ src, ThorShipReads.run (Physical.effective x) (prepare p (request x)) = some src ∧
      Argv.parse x.argv = some src.command ∧
      ThorShipReads.run (Physical.effective x) (Physical.files src.root) = some src.entries ∧
      policy = src.settings p ∧ ∃ n view,
        ThorShipReads.run (Physical.effective x) (Syntax.read p src n) = some view ∧
        ThorShipReads.run (Physical.effective x) (s p src view) = some result := by
  obtain ⟨n,used⟩ := finite.mp ok
  have ran := congrArg (Option.map Prod.fst) used
  rw [ThorShipReads.agreement] at ran
  simp only [job,ThorShipReads.chain,ThorShipReads.run,Option.map_some,
    Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at ran
  obtain ⟨src,taken,view,seen,v,read,rfl,rfl⟩ := ran
  have fact := prepared taken
  exact ⟨src,taken,fact.1,fact.2.2.2.2.1,rfl,n,view,seen,read⟩

noncomputable def classify (s : Source) (p : Platform) (x : Input) : Reading :=
  match observe s p x with
  | some ((_,judgment),_) => judgment
  | none => .outside

noncomputable def configuration (s : Source) (p : Platform) (x : Input) :=
  (observe s p x).map fun result => result.1.1

def files (rs : Trace) : Tree := rs.filterMap fun
  | (.file dir name,.data bs) => some (key dir name,bs)
  | _ => none

noncomputable def originals (s : Source) (p : Platform) (x : Input) : Tree :=
  match observe s p x with
  | some (_,rs) => files rs
  | none => []

structure Specification where
  laws : Locals.Rules
  engine : Odin.Engine
  paths : Odin.Paths
  equipment : Scope.Equipment

noncomputable def Specification.thor (s : Specification) : Source := Locals.judge s.laws

def Specification.resources (s : Specification) := Scope.admitted s.equipment s.laws

def Specification.scheduling (_s : Specification) := Schedule.allowed

def Specification.odin (s : Specification) := Odin.interpret s.paths s.engine

def Specification.reader (s : Specification) := Start.reader s.odin

noncomputable def Specification.contract (s : Specification) : Interface :=
  ⟨classify s.thor,originals s.thor,s.reader,s.resources,s.scheduling⟩

theorem contains {rs name bs} (member : (name,bs) ∈ files rs) :
    ∃ dir leaf, key dir leaf = name ∧
      (ThorShipReads.Query.file dir leaf,ThorShipReads.Value.data bs) ∈ rs := by
  obtain ⟨⟨q,v⟩,read,selected⟩ := List.mem_filterMap.mp member
  cases q <;> cases v <;> try contradiction
  cases selected
  exact ⟨_,_,rfl,read⟩

theorem resolves {tree : Tree} {name bs} (ok : tree.lookup name = some bs) :
    (name,bs) ∈ tree := by
  induction tree with
  | nil => contradiction
  | cons pair rest ih =>
    obtain ⟨k,v⟩ := pair
    by_cases h : k = name
    · subst k
      rw [List.lookup_cons_self] at ok
      cases ok
      exact List.mem_cons_self
    · have other : (name == k) = false := by simp [Ne.symm h]
      exact List.mem_cons_of_mem _ (ih (by simpa [List.lookup,other,h] using ok))

def Original (x : Input) (site : Site) :=
  ∃ dir leaf bs, key dir leaf = site.1 ∧
    Physical.effective x (.file dir leaf) = some (.data bs) ∧
    site.2.1 ≤ site.2.2 ∧ site.2.2 ≤ bs.length

theorem underlying {s p x site} (ok : inside (originals s p x) site) : Original x site := by
  obtain ⟨bs,lookup,range⟩ := ok
  unfold originals at lookup
  split at lookup
  · rename_i seen
    obtain ⟨dir,leaf,eq,used⟩ := contains (resolves lookup)
    have actual := ThorShipReads.observed.mp (validLog seen)
    exact ⟨dir,leaf,bs,eq,actual _ _ used,range⟩
  · contradiction

theorem explained {s p x ds} (ok : reported (originals s p x) ds) :
    ∀ n ∈ ds, Original x n.primary ∧ ∀ site ∈ n.related, Original x site := by
  intro n member
  obtain ⟨_,first,more⟩ := ok n member
  exact ⟨underlying first,fun k h => underlying (more k h)⟩

-- A second effective filesystem with the same answers, including
-- directory listings and negative queries, preserves BOTH the judgment
-- and the map available to diagnostics.
theorem replay {s p x y result rs} (same : request y = request x)
    (ran : observe s p x = some (result,rs))
    (reads : ThorShipReads.valid (Physical.effective y) rs) :
    classify s p y = result.2 ∧ configuration s p y = some result.1 ∧ originals s p y = originals s p x := by
  have kept : observe s p y = some (result,rs) := by
    obtain ⟨n,hit⟩ := finite.mp ran
    apply finite.mpr
    rw [same]
    exact ⟨n,ThorShipReads.replay hit reads⟩
  simp [classify,configuration,originals,kept,ran]

theorem absent {s p x} (fail : observe s p x = none) :
    classify s p x = .outside ∧ originals s p x = [] := by
  simp [classify,originals,fail]

example : files [(.file "p" "empty",.data []),(.file "p" "lost",.missing),
    (.tool "p/a",.data [1]),(.listing "p",.members ["a"]),(.file "p" "a",.data [2])]
    = [("p/empty",[]),("p/a",[2])] := by decide +kernel

end Production.Origins
