import HCallFrame

namespace Practical.Hardening.Compose
open Practical.Hardening Practical.Hardening.Storage Practical.Hardening.CallFrame
open Practical.Hardening.Control (Code Beyond Finishes beginAt)
open Practical.Hardening.Execution Practical.Hardening.Specialize
set_option autoImplicit false

-- Frames are ordered from the outermost caller to the innermost. Check
-- every prefix even if a selected body stops before returning a value.
def descend : List Frame → State → State
  | [], s => s
  | f::fs, s => descend fs (enter f s)

def prepared : List Frame → State → Bool
  | [], _ => true
  | f::fs, s => scan s.next s f.before && prepared fs (enter f s)

def Prefixes : List Frame → State → Prop
  | [], _ => True
  | f::fs, s => Safe s.next s f.before ∧ protects s.next s (enter f s) ∧
      Prefixes fs (enter f s)

theorem descent {fs s} (ok : Valid s) (pass : prepared fs s) :
    Prefixes fs s ∧ Valid (descend fs s) := by
  induction fs generalizing s with
  | nil => exact ⟨trivial,ok⟩
  | cons f fs ih =>
    obtain ⟨front,tail⟩ := Bool.and_eq_true_iff.mp pass
    obtain ⟨body,kept⟩ := entry (f := f) ok front
    obtain ⟨checked,last⟩ := ih kept.2.1 tail
    exact ⟨⟨body,kept,checked⟩,last⟩

-- The caller receives the exact snapshot returned by the inner frame.
-- There is no independently supplied intermediate entry or result state.
def unwind : List Frame → State → Packet → Option Packet
  | [], _, r => some r
  | f::fs, s, r => do
    let mid ← unwind fs (enter f s) r
    if accepts f s mid then some (finish f s mid) else none

def LinkedFrames : List Frame → State → Packet → Packet → Prop
  | [], _, r, t => t = r
  | f::fs, s, r, t => ∃ mid, LinkedFrames fs (enter f s) r mid ∧
      Good (enter f s) mid ∧ mid.values.map Option.isSome = f.expects ∧
      Safe s.next (resume f s mid) (f.after.map Op.use) ∧
      Accounted f s mid ∧ t = finish f s mid ∧ t.values.map Option.isSome = f.shape

theorem chain {fs s r t} (ok : Valid s) (pass : prepared fs s)
    (leaf : Good (descend fs s) r) (done : unwind fs s r = some t) :
    LinkedFrames fs s r t ∧ Good s t := by
  induction fs generalizing s t with
  | nil =>
    simp only [unwind,Option.some.injEq] at done
    exact ⟨done.symm,done ▸ leaf⟩
  | cons f fs ih =>
    obtain ⟨front,tail⟩ := Bool.and_eq_true_iff.mp pass
    simp only [unwind,Bind.bind,Option.bind_eq_some_iff] at done
    obtain ⟨mid,next,h⟩ := done
    split at h
    · rename_i yes
      cases h
      obtain ⟨trace,good⟩ := ih (entry (f := f) ok front).2.2.1 tail leaf next
      obtain ⟨expects,safe,post,shape,paid⟩ := composed ok front good yes
      exact ⟨⟨mid,trace,good,expects,safe,paid,rfl,shape⟩,post⟩
    · contradiction

def returned (s : State) (p : Returns.Path) : Packet :=
  ⟨Returns.unwound s p,Returns.saved s p⟩

theorem result {s p shape} (yes : Returns.Sound s p shape) :
    Good s (returned s p) ∧ (returned s p).values.map Option.isSome = shape := by
  obtain ⟨_,_,_,kept,_,layout,_,exactOwners,_⟩ := yes
  exact ⟨⟨kept,exactOwners⟩,layout⟩

structure Program where
  callers : List Frame
  target : Selection.Site
  shape : List Bool
  body : Key → Option Code

-- Stage 3 checks the selected body with an identity continuation. Only
-- after it has checked the layout do we route those same positions back.
def routine (shape : List Bool) (body : Code) : Route.Routine :=
  ⟨body,[],shape.zipIdx.map fun (b,i) => if b then some i else none⟩

def library (p : Program) (s : State) : Selection.Library :=
  ⟨descend p.callers s,p.shape,fun k => (p.body k).map (routine p.shape)⟩

def exits (p : Program) (s : State) (fuel : Nat) (k : Key) : Bool :=
  ((library p s).body k).any fun r =>
    (Route.derive fuel r).any fun paths =>
      paths.normal.all fun path =>
        (unwind p.callers s (returned (descend p.callers s) path)).isSome

def check (p : Program) (s : State) (fuel : Nat) : Bool :=
  prepared p.callers s && Selection.check p.target (library p s) fuel &&
    (Selection.collect p.target fuel).any (fun ks => ks.all (exits p s fuel))

def Verified (p : Program) (s : State) (fuel : Nat) :=
  Prefixes p.callers s ∧ Selection.Complete p.target fuel ∧
  ∀ k, Selection.Chooses p.target k →
    ∃ code, p.body k = some code ∧
      (∀ env, ¬ Beyond env fuel (beginAt code)) ∧
      (∀ env o, Finishes env (beginAt code) o →
        Route.Checked (descend p.callers s) (routine p.shape code) p.shape o) ∧
      ∀ env ops pending out, Finishes env (beginAt code) (.normal ops pending out) →
        let packet := returned (descend p.callers s) ⟨ops,pending,out,[],[]⟩
        Good (descend p.callers s) packet ∧ packet.values.map Option.isSome = p.shape ∧
        ∃ t, LinkedFrames p.callers s packet t ∧ Good s t

theorem coverage {p s fuel} (ok : Valid s) (pass : check p s fuel) : Verified p s fuel := by
  simp only [check,Bool.and_eq_true] at pass
  obtain ⟨⟨start,accepted⟩,ends⟩ := pass
  obtain ⟨prefixes,base⟩ := descent ok start
  obtain ⟨complete,all⟩ := Selection.coverage (b := library p s) base accepted
  cases eq : Selection.collect p.target fuel with
  | none => simp [eq] at ends
  | some ks =>
    simp only [eq,Option.any_some,List.all_eq_true] at ends
    refine ⟨prefixes,complete,?_⟩
    intro k hit
    obtain ⟨r,found,bound,paths⟩ := all k hit
    have finishAll := ends k ((Selection.collected eq).2 k |>.mpr hit)
    simp only [exits,found,Option.any_some] at finishAll
    cases hd : Route.derive fuel r with
    | none => simp [hd] at finishAll
    | some ps =>
      simp only [hd,Option.any_some,List.all_eq_true,Option.isSome_iff_exists] at finishAll
      simp only [library,Option.map_eq_some_iff] at found
      obtain ⟨body,lookup,rfl⟩ := found
      refine ⟨body,lookup,bound,paths,?_⟩
      intro env ops pending out normal
      let r := routine p.shape body
      let path : Returns.Path := ⟨ops,pending,out,r.caller,r.send⟩
      have inside : path ∈ ps.normal := ((Route.exact hd).2.2.1 path).mpr
        ⟨.normal ops pending out,⟨env,normal⟩,rfl⟩
      have bodyOK : Returns.Sound (descend p.callers s) path p.shape :=
        paths env (.normal ops pending out) normal
      obtain ⟨leaf,layout⟩ := result bodyOK
      obtain ⟨t,done⟩ := finishAll path inside
      exact ⟨leaf,layout,t,chain ok start leaf done⟩

-- A selected callee's entry read must hold at the remapped cell, even
-- through an arbitrary number of wrappers. No liveness hypothesis on that
-- cell is required of the proof. Header-only inputs need no such read.
theorem demand {p s fuel} (ok : Valid s) (pass : check p s fuel)
    {k body env i rest pending out} (hit : Selection.Chooses p.target k)
    (chosen : p.body k = some body)
    (normal : Finishes env (beginAt body)
      (.normal (.use (.inspect i) :: rest) pending out)) :
    let t := descend p.callers s
    t.live (t.slot i) := by
  obtain ⟨code,found,_,paths,_⟩ := (coverage ok pass).2.2 k hit
  cases Option.some.inj (found.symm.trans chosen)
  have h : Returns.Sound (descend p.callers s)
      ⟨.use (.inspect i)::rest,pending,out,[],(routine p.shape body).send⟩ p.shape :=
    paths env _ normal
  exact (h.1 [] (.inspect i) rest rfl).1

-- When the outer caller returns only inline values, no live, newly
-- allocated generation can escape. This follows for the whole chain,
-- including allocations made before entering the wrapped call.
theorem scalarExit {f fs s r t} (ok : Valid s) (pass : prepared (f::fs) s)
    (leaf : Good (descend (f::fs) s) r) (done : unwind (f::fs) s r = some t)
    (inlineOnly : true ∉ f.shape) :
    ∀ o, t.heap.live o = s.live o := by
  obtain ⟨trace,post⟩ := chain ok pass leaf done
  obtain ⟨_,_,_,_,_,_,_,shape⟩ := trace
  intro o
  by_cases old : o < s.next
  · exact post.1.2.2 _ old
  have before : s.live o = false := by
    cases h : s.live o with
    | true => exact (old (ok.2 o h)).elim
    | false => rfl
  rw [before]
  cases h : t.heap.live o with
  | false => rfl
  | true =>
    have member := (post.2.2 o).mpr ⟨Nat.le_of_not_gt old,h⟩
    obtain ⟨slot,mem,value⟩ := List.mem_filterMap.mp member
    change slot = some o at value
    subst slot
    apply False.elim
    apply inlineOnly
    rw [← shape]
    exact List.mem_map.mpr ⟨some o,mem,rfl⟩

end Practical.Hardening.Compose
