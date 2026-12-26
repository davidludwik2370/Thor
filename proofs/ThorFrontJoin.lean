import ThorFrontCompose
import ThorFrontSpecialize

/- Project one closed scalar file out of a checked multi-file report.
   Preserve every source offset. Only references to that file may receive
   local file ID zero, including default arguments and callback targets. -/
namespace ThorFrontJoin
open ThorInput (Bytes)
open ThorFrontFiles ThorFrontDiscovery ThorFrontDispatch ThorFrontCompose

def rebase (file : Nat) (loc : Location) : Location :=
  (if loc.1 == file then 0 else loc.1 + 1, loc.2)

theorem localOnly {i p q} : rebase i p = (0,q) ↔ p = (i,q) := by
  obtain ⟨f,n⟩ := p
  by_cases h : f = i <;> simp [rebase,h]

theorem faithful {i a b} (ok : rebase i a = rebase i b) : a = b := by
  obtain ⟨f,n⟩ := a
  obtain ⟨g,m⟩ := b
  by_cases h : f = i <;> by_cases e : g = i <;> simp [rebase,h,e] at ok ⊢
  all_goals simp_all

def selected (i : Nat) (s : Selected) : Selected :=
  { s with procedure := rebase i s.procedure, arguments := s.arguments.map (·.map (rebase i)) }

def call (i : Nat) (o : Observation) : Observation :=
  ⟨rebase i o.callSite,o.symbol.map (rebase i),o.plans.map (selected i),o.inferred⟩

def slice (i : Nat) (rows : List Row) (env : List (String × String)) :=
  (rows.filter (fun r => r.proc.1 == i && r.subst == env)).flatMap fun r =>
    (r.calls ++ r.via).map (call i)

theorem fromRow {o i rows env} : o ∈ slice i rows env ↔
    ∃ r ∈ rows, r.proc.1 = i ∧ r.subst = env ∧ ∃ orig ∈ r.calls ++ r.via, call i orig = o := by
  simp [slice,and_assoc,or_and_right,exists_or]

-- The earlier scalar reader queries the indirect site in a plain
-- environment. For the fixed endomorphism with R=int, the composed
-- resolver additionally records R on the plan. Compare the full binding
-- first in Compose, then project only that exact shape for scalar replay.
def plainQuery (o : Observation) : Option Observation := do
  let [p] := o.plans | none
  guard (p.substitutions == [("R","int")] && o.inferred == "int")
  return {o with plans := [{p with substitutions := []}]}

theorem projectedQuery {o a} (ok : plainQuery o = some a) :
    ∃ p, o.plans = [p] ∧ p.substitutions = [("R","int")] ∧
      o.inferred = "int" ∧ a = {o with plans := [{p with substitutions := []}]} := by
  unfold plainQuery at ok
  split at ok
  · rename_i p eq
    simp [guard,Option.bind_eq_some_iff] at ok
    exact ⟨p,eq,ok.1.1,ok.1.2,ok.2.symm⟩
  · contradiction

def querySites (i : Nat) (rows : List Row) :=
  (rows.filter (fun r => r.proc.1 == i && r.subst == [("R","int")])).flatMap fun r =>
    r.via.filterMap fun o => plainQuery (call i o)

theorem fromQuery {i rows o} (mem : o ∈ querySites i rows) :
    ∃ r ∈ rows, r.proc.1 = i ∧ r.subst = [("R","int")] ∧
      ∃ orig ∈ r.via, plainQuery (call i orig) = some o := by
  simpa [querySites,and_assoc] using mem

def localReport (i : Nat) (rows : List Row) : ThorFrontSpecialize.Report :=
  ⟨slice i rows [] ++ querySites i rows,slice i rows [("T","int")],slice i rows [("T","i32")],
    ((rows.filter (fun r => r.proc.1 == i)).flatMap fun r =>
      r.links.map (fun ref => (ref.1,rebase i ref.2))).eraseDups⟩

def joined (img : Image) (root : String) (flags : Flags) (r : Report)
    (i : Nat) (u : ThorCallInput.Input) (dst : Bytes) : Bool :=
  (check img root flags r).any fun (w,_) =>
    w.catalog.hs[i]?.any fun h =>
      h.active && decide (u.src = h.source.raw) &&
      ThorFrontSpecialize.paired u (localReport i r.rows) dst

theorem sameFile {img root flags r i u dst}
    (ok : joined img root flags r i u dst = true) :
    ∃ w ns dirs hs h out, check img root flags r = some (w,ns) ∧
      ThorFrontGraph.packages img root = some dirs ∧ ThorFrontGraph.headers img dirs = some hs ∧
      hs[i]? = some h ∧ h.active = true ∧ u.src = h.source.raw ∧
      ThorCallInput.reconstruct u = some out ∧ out.expected = dst ∧
      ThorFrontSpecialize.replay u.src (localReport i r.rows) = some out.graph ∧
      ThorCalls.closed out.graph ∧ ThorFrames.agrees out.graph (ThorFrames.compile out.graph) := by
  unfold joined at ok
  cases e : check img root flags r with
  | none => simp [e] at ok
  | some pair =>
    obtain ⟨w,ns⟩ := pair
    cases j : w.catalog.hs[i]? with
    | none => simp [e,j] at ok
    | some h =>
      simp [e,j] at ok
      obtain ⟨dirs,hs,c,paths,_,headers,_,raw,world,_⟩ := certificate e
      obtain ⟨out,built,eq,matched,closed,frames⟩ := ThorFrontSpecialize.emitted ok.2
      have cat : w.catalog = c := by
        simp only [ThorFrontCatalog.assemble,bind,Option.bind_eq_some_iff] at world
        obtain ⟨_,_,_,_,_,_,_,_,_,_,result⟩ := world
        cases result
        rfl
      have image : c.hs = hs := by
        simp only [ThorFrontCatalog.read,bind,Option.bind_eq_some_iff] at raw
        obtain ⟨_,_,result⟩ := raw
        cases result
        rfl
      rw [cat,image] at j
      exact ⟨w,ns,dirs,hs,h,out,rfl,paths,headers,j,ok.1.1,ok.1.2,built,eq,matched,closed,frames⟩

end ThorFrontJoin
