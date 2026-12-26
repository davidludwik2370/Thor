import ThorFamilyTraversal

/- An executable visits every concrete procedure, including the scalar fn
   which main never calls. Reachability here is the frontend's static work
   list, not a prediction of dynamic calls. -/
namespace ThorFamilyReach
open ThorScalar (File admissible)
open ThorFamilyWorld (body mainBody world colon finish)
open ThorFamilyLocalTrace (context)
open ThorFamilyTraversal (execution start)
open ThorFrontApply (Key)
open ThorFrontBodies
open ThorFrontExpr (Trace)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def key (lib : Bool) (f : File) : Key := ⟨(0,colon lib f+3),[]⟩
def entry (f : File) : Key := ⟨(0,finish false f+10),[]⟩

def nodes (lib : Bool) (f : File) : Nodes :=
  (key lib f,execution lib f) :: if lib then [] else [(entry f,{})]

theorem apart (f) : (key false f).proc ≠ (entry f).proc := by
  have le : ThorFamilyLex.pivot false f ≤ finish false f :=
    (ThorFamilyWorld.endOf _ _ _).2.1
  intro h
  have eq : colon false f + 3 = finish false f + 10 := congrArg Prod.snd h
  unfold colon at eq
  unfold ThorFamilyLex.pivot at le
  omega

theorem findBody (lib f) :
    (world lib f).bodies.find? (·.start == (key lib f).proc) = some (body lib f) := by
  change ((body lib f) :: _).find? _ = _
  rw [List.find?_cons,show (body lib f).start = (key lib f).proc from rfl,
    beq_self_eq_true]

theorem findEntry (f) :
    (world false f).bodies.find? (·.start == (entry f).proc) =
      some (mainBody (finish false f)) := by
  change [body false f,mainBody (finish false f)].find? _ = _
  simp only [List.find?_cons,show (body false f).start = (key false f).proc from rfl,
    beq_eq_false_iff_ne.mpr (apart f),
    show (mainBody (finish false f)).start = (entry f).proc from rfl,
    beq_self_eq_true]

theorem scalar {lib f} (ok : admissible lib f) :
    analyze (world lib f) (key lib f) = some (execution lib f) := by
  have allowed : ThorFrontApply.admitted (body lib f) (key lib f).env = true := rfl
  have ctx : ThorFrontExpr.Context.mk (world lib f) (body lib f) (key lib f) = context lib f := rfl
  obtain ⟨initialState,finalState⟩ := ThorFamilyTraversal.run ok
  simp only [analyze,findBody,allowed,ctx,initialState,finalState,guard,ite_true,
    Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  rfl

theorem empty (f) : analyze (world false f) (entry f) = some {} := by
  simp only [analyze,findEntry,Option.bind_eq_bind,Option.bind_some]
  rfl

theorem ordered (lib f) :
    roots (world lib f) = (nodes lib f).map Prod.fst := by cases lib <;> rfl

theorem noCalls {lib f k t} (seen : (k,t) ∈ nodes lib f) :
    t.uses = [] ∧ t.via = [] ∧ t.flow = .skip ∧ successors k t = [] := by
  cases lib <;> simp [nodes] at seen
  · rcases seen with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact ⟨rfl,rfl,rfl,rfl⟩
  · obtain ⟨rfl,rfl⟩ := seen
    exact ⟨rfl,rfl,rfl,rfl⟩

theorem minimal {lib f} (ok : admissible lib f) :
    walk (world lib f) ((nodes lib f).length+1) (roots (world lib f)) [] =
      some (nodes lib f) := by
  rw [ordered]
  have stop : successors (key lib f) (execution lib f) = [] := rfl
  cases lib
  · have ne : (entry f == key false f) = false := by
      exact beq_eq_false_iff_ne.mpr fun eq => apart f (congrArg Key.proc eq.symm)
    simp only [nodes,Bool.false_eq_true,ite_false,List.length_cons,List.length_nil,
      List.map_cons,List.map_nil,walk,List.find?_cons,List.contains_cons,List.contains_nil,
      beq_self_eq_true,ne,Bool.not_true,Bool.not_false,Bool.false_or,Bool.or_false,
      Bool.true_or,List.cons_append,show successors (entry f) {} = [] from rfl,scalar ok,empty,Option.bind_eq_bind,Option.bind_some,
      List.nil_append,stop,List.append_nil]
    rfl
  · simp only [nodes,ite_true,List.length_cons,List.length_nil,List.map_cons,List.map_nil,
      walk,List.find?_cons,List.contains_cons,List.contains_nil,beq_self_eq_true,
      Bool.not_true,Bool.not_false,Bool.or_false,ite_true,
      scalar ok,Option.bind_eq_bind,Option.bind_some,List.nil_append,stop,List.append_nil]
    rfl


-- Every successful run needs one step per new key and a final stop.
theorem cost {w n todo seen out} (run : walk w n todo seen = some out) :
    out.length < n + seen.length := by
  induction n generalizing seen todo with
  | zero => contradiction
  | succ n ih =>
    rw [walk] at run
    split at run
    · cases run; omega
    · obtain ⟨tr,_,rest⟩ := Option.bind_eq_some_iff.mp run
      have lower := ih rest
      simp only [List.length_append,List.length_cons,List.length_nil] at lower
      omega

theorem budget {lib f} (ok : admissible lib f) (fuel) :
    walk (world lib f) fuel (roots (world lib f)) [] =
      if (nodes lib f).length < fuel then some (nodes lib f) else none := by
  split
  · exact ThorFrontClosure.extend (minimal ok) _ (by omega)
  · rename_i low
    cases run : walk (world lib f) fuel (roots (world lib f)) [] with
    | none => rfl
    | some out =>
      have eq := ThorFrontClosure.extend run _ (show (nodes lib f).length+1 ≥ fuel by omega)
      rw [minimal ok] at eq
      cases Option.some.inj eq
      have lower := cost run
      simp at lower
      omega

theorem exact {lib f} (ok : admissible lib f) :
    ((nodes lib f).map Prod.fst).Nodup ∧ Closed (world lib f) (nodes lib f) ∧
      ∀ k, k ∈ (nodes lib f).map Prod.fst ↔ Reached (world lib f) k :=
  exactKeys (minimal ok)

theorem reachable {lib f} (ok : admissible lib f) (k) :
    Reached (world lib f) k ↔ k = key lib f ∨ (lib = false ∧ k = entry f) := by
  rw [← (exact ok).2.2]
  cases lib <;> simp [nodes]

end ThorFamilyReach
