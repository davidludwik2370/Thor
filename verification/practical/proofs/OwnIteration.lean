import OwnBranches

namespace Practical.Own
set_option autoImplicit false
variable {α β : Type}

-- Local registrations are in execution order. The outer registrations on a
-- return survive this block. The state can include diagnostics and values.
structure Raw (α : Type) where
  exit : Exit α
  localStack : List Nat

def unwind (cleanup : Nat → α → α) (r : Raw α) : Exit α :=
  if r.exit.control == .stop then r.exit else
  { r.exit with state := r.localStack.reverse.foldl (fun a d => cleanup d a) r.exit.state }

theorem newest_first (cleanup : Nat → α → α) (ds : List Nat) (last : Nat) (x : α) :
    (ds ++ [last]).reverse.foldl (fun a d => cleanup d a) x =
    ds.reverse.foldl (fun a d => cleanup d a) (cleanup last x) := by simp

structure Aligned (R : α → β → Prop) (x : Exit α) (y : Exit β) : Prop where
  ctrl : x.control = y.control
  site : x.site = y.site
  pending : x.pending = y.pending
  related : R x.state y.state

theorem after_cleanup {R : α → β → Prop} {act : Nat → α → α} {check : Nat → β → β}
    (each : ∀ d x y, R x y → R (act d x) (check d y))
    {x : Raw α} {y : Raw β} (m : Aligned R x.exit y.exit)
    (same : x.localStack = y.localStack) :
    Aligned R (unwind act x) (unwind check y) := by
  have lift : ∀ ds : List Nat, ∀ a b, R a b →
      R (ds.foldl (fun s d => act d s) a) (ds.foldl (fun s d => check d s) b) := by
    intro ds
    induction ds with
    | nil => exact fun _ _ h => h
    | cons hd rest ih => exact fun a b h => ih _ _ (each hd a b h)
  unfold unwind
  rw [m.ctrl, same]
  split
  · exact m
  · exact ⟨m.ctrl,m.site,m.pending,lift _ _ _ m.related⟩

def more (target : Nat) (c : Control) : Bool :=
  c == .next || c == .continueAt target

def outward (target : Nat) (e : Exit α) : Exit α :=
  if e.control == .breakAt target || e.control == .continueAt target
    then {e with control := .next} else e

theorem targets (i j : Nat) (other : i ≠ j) (p : List Nat) (s : Nat) (v : α) :
    more i (.continueAt i) ∧ ¬more i (.breakAt i) ∧ ¬more i (.continueAt j) ∧
    (outward i ⟨.continueAt j,s,p,v⟩).control = .continueAt j ∧
    (outward i ⟨.breakAt j,s,p,v⟩).control = .breakAt j ∧
    (outward i ⟨.ret,s,p,v⟩).key = (.ret,some (s,p)) := by
  simp [outward,more,Exit.key,Ne.symm other]

def merge (join : α → α → α) : List α → Option α
  | [] => none
  | a :: rest => some (rest.foldl join a)

theorem merged {join : α → α → α} {ok : α → Prop}
    (keep : ∀ a b, ok a ∨ ok b → ok (join a b))
    {xs : List α} {x} (member : x ∈ xs) (yes : ok x) :
    ∃ y, merge join xs = some y ∧ ok y := by
  cases xs with
  | nil => contradiction
  | cons a rest =>
    refine ⟨_,rfl,?_⟩
    change ok (rest.foldl join a)
    induction rest generalizing a with
    | nil =>
      have eq := List.mem_singleton.mp member
      exact eq ▸ yes
    | cons b tail ih =>
      have all : ∀ (z : α), ok z → ok (tail.foldl join z) := by
        intro z hz
        exact List.foldlRecOn (motive := ok) tail join hz
          (fun _ h _ _ => keep _ _ (.inl h))
      rcases List.mem_cons.mp member with rfl | h
      · exact all _ (keep _ _ (.inl yes))
      rcases List.mem_cons.mp h with rfl | rest
      · exact all _ (keep _ _ (.inr yes))
      · exact ih _ (.tail _ rest)

-- A concrete walk records every earlier iteration's incoming state, even
-- if the final result no longer refers to it. Body may depend on ordinal.
abbrev Body (α : Type) := Nat → α → List (Exit α)

inductive Walk (target : Nat) (body : Body α) :
    Nat → Nat → α → List (Nat × α) → Exit α → Prop
  | zero {i x} : Walk target body 0 i x [] ⟨.next,0,[],x⟩
  | leave {n i x e} (hit : e ∈ body i x) (done : more target e.control = false) :
      Walk target body (n+1) i x [(i,x)] (outward target e)
  | last {i x e} (hit : e ∈ body i x) (again : more target e.control) :
      Walk target body 1 i x [(i,x)] (outward target e)
  | again {n i x e visited result} (hit : e ∈ body i x) (go : more target e.control)
      (rest : Walk target body (n+1) (i+1) e.state visited result) :
      Walk target body (n+2) i x ((i,x)::visited) result

structure Plan (α : Type) where
  heads : List (Nat × α)
  exits : List (Exit α)

def scan (target : Nat) (body : Body α) (join : α → α → α) :
    Nat → Nat → α → Plan α
  | 0, _, x => ⟨[],[⟨.next,0,[],x⟩]⟩
  | 1, i, x => ⟨[(i,x)],(body i x).map (outward target)⟩
  | n+2, i, x =>
    let batch := body i x
    let early := (batch.filter (fun e => !more target e.control)).map (outward target)
    let back := (batch.filter (fun e => more target e.control)).map Exit.state
    match merge join back with
    | none => ⟨[(i,x)],early⟩
    | some h =>
      let tail := scan target body join (n+1) (i+1) h
      ⟨(i,x)::tail.heads,early ++ tail.exits⟩

def Includes (R : α → β → Prop) (p : Plan β) (visited : List (Nat × α)) (result : Exit α) :=
  (∀ i x, (i,x) ∈ visited → ∃ y, (i,y) ∈ p.heads ∧ R x y) ∧
  ∃ out ∈ p.exits, Aligned R result out

theorem aligned_out {R : α → β → Prop} {e : Exit α} {f : Exit β}
    (h : Aligned R e f) (t) : Aligned R (outward t e) (outward t f) := by
  unfold outward
  rw [h.ctrl]
  split
  · exact ⟨rfl,h.site,h.pending,h.related⟩
  · exact h

def Simulates (R : α → β → Prop) (body : Body α) (check : Body β) :=
  ∀ i x y, R x y → ∀ e ∈ body i x, ∃ f ∈ check i y, Aligned R e f

theorem unwind_simulates {R : α → β → Prop}
    {act : Nat → α → α} {check : Nat → β → β}
    (each : ∀ d x y, R x y → R (act d x) (check d y))
    (body : Nat → α → List (Raw α)) (summary : Nat → β → List (Raw β))
    (step : ∀ i x y, R x y → ∀ e ∈ body i x, ∃ f ∈ summary i y,
      Aligned R e.exit f.exit ∧ e.localStack = f.localStack) :
    Simulates R (fun i x => (body i x).map (unwind act))
      (fun i y => (summary i y).map (unwind check)) := by
  intro i x y xy e mem
  obtain ⟨a,h,rfl⟩ := List.mem_map.mp mem
  obtain ⟨b,k,m,same⟩ := step _ _ _ xy _ h
  exact ⟨_,List.mem_map_of_mem k,after_cleanup each m same⟩

theorem scan_all {R : α → β → Prop} {body : Body α} {check : Body β}
    {join : β → β → β} {target n i x visited result y}
    (step : Simulates R body check)
    (keep : ∀ z a b, R z a ∨ R z b → R z (join a b))
    (path : Walk target body n i x visited result) (first : R x y) :
    Includes R (scan target check join n i y) visited result := by
  induction path generalizing y with
  | zero =>
    exact ⟨by simp,_,List.mem_singleton_self _,⟨rfl,rfl,rfl,first⟩⟩
  | @last i x e hit _ =>
    obtain ⟨f,mem,ok⟩ := step _ _ _ first _ hit
    rw [scan]
    refine ⟨?_,_,List.mem_map_of_mem mem,aligned_out ok _⟩
    intro j z h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
    exact ⟨y,List.mem_singleton_self _,first⟩
  | @leave n i x e hit done =>
    obtain ⟨f,mem,ok⟩ := step _ _ _ first _ hit
    have out : f ∈ (check i y).filter (fun g => !more target g.control) :=
      List.mem_filter.mpr ⟨mem,by simp [← ok.ctrl,done]⟩
    cases n with
    | zero =>
      rw [scan]
      refine ⟨?_,_,List.mem_map_of_mem mem,aligned_out ok _⟩
      intro j z h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
      exact ⟨y,List.mem_singleton_self _,first⟩
    | succ n =>
      simp only [scan]
      split <;> constructor
      · intro j z h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
        exact ⟨y,List.mem_singleton_self _,first⟩
      · exact ⟨_,List.mem_map_of_mem out,aligned_out ok _⟩
      · intro j z h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
        exact ⟨y,List.mem_cons_self,first⟩
      · exact ⟨_,List.mem_append_left _ (List.mem_map_of_mem out),aligned_out ok _⟩
  | @again n i x e visited result hit go _ ih =>
    obtain ⟨f,mem,ok⟩ := step _ _ _ first _ hit
    have back : f ∈ (check i y).filter (fun g => more target g.control) :=
      List.mem_filter.mpr ⟨mem,ok.ctrl ▸ go⟩
    obtain ⟨head,hmerge,covered⟩ := merged (keep e.state)
      (List.mem_map_of_mem (f := Exit.state) back) ok.related
    obtain ⟨heads,out,memOut,same⟩ := ih covered
    simp only [scan, hmerge]
    refine ⟨?_,out,List.mem_append_right _ memOut,same⟩
    intro j z h
    rcases List.mem_cons.mp h with eq | later
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨y,List.mem_cons_self,first⟩
    · obtain ⟨v,seen,good⟩ := heads j z later
      exact ⟨v,List.mem_cons_of_mem _ seen,good⟩

abbrev Represents (p : Path) (f : Facts) := Covers f p

-- Every visited loop head and every surviving continuation must pass.
-- A later write cannot retroactively justify a read in an earlier iteration.
theorem checked_walk {body : Body Path} {check : Body Facts} {issue split}
    {target n i x visited result y}
    (step : Simulates Represents body check)
    (path : Walk target body n i x visited result) (first : Covers y x)
    (plan : Plan Facts) (eq : plan = scan target check (widen issue) n i y) :
    (∀ j z, (j,z) ∈ visited → ∃ f, (j,f) ∈ plan.heads ∧ Covers f z) ∧
    (collect issue split plan.exits result.key).holds (fun f => Covers f result.state) := by
  subst plan
  obtain ⟨heads,f,mem,ok⟩ := scan_all step
    (fun _ _ _ => widen_covers issue) path first
  have key : result.key = f.key := by simp [Exit.key,ok.ctrl,ok.site,ok.pending]
  rw [key]
  exact ⟨heads,all_paths mem ok.related _ _⟩

end Practical.Own
