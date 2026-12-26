import VetFlow

namespace VetFlow
open VetGenerations

def select (f : State → Code) : Code where
  run s := (f s).run s
  check s := (f s).check s
  total s := (f s).total s
  sound s := (f s).sound s

-- A checked identity transfer consumes one live whole generation. All
-- aliases still refer to the retired generation, including deferred users.
def handoff (dst arg : Nat) : Code where
  run s r := r = (use s arg true (fun v => move s v dst)).map (·, Exit.fall)
  check s k := match use s arg true (fun v => move s v dst) with
    | some t => k t .fall
    | none => false
  total _ := ⟨_,rfl⟩
  sound s k r ok trace := by
    subst r
    cases h : use s arg true (fun v => move s v dst) with
    | none => simp [h] at ok
    | some t => simpa [h,holds] using ok

theorem transfer_checked {dst arg s k} (ok : (handoff dst arg).check s k) :
    ∃ v, s.get arg = some v ∧ v.owner ∧ s.alive v.root ∧
      (move s v dst).alive v.root = false ∧
      (move s v dst).get dst = some ⟨s.live.length,true⟩ ∧
      (move s v dst).alive s.live.length ∧ k (move s v dst) .fall := by
  have found : (use s arg true (fun v => move s v dst)).isSome := by
    cases h : use s arg true (fun v => move s v dst) with
    | none => simp [handoff,h] at ok
    | some => rfl
  obtain ⟨v,get,live,owner⟩ := (use_exact ..).mp found
  have own := owner rfl
  obtain ⟨gone,slot,valid,_⟩ := move_expires_aliases s v dst own live
  refine ⟨v,get,own,live,gone,by simpa [own] using slot,valid,?_⟩
  simpa [handoff,use,get,VetOwnership.admit,own,live,guard] using ok

-- Capture the result header at return, then revalidate it after defers.
def result (x : Nat) := select fun s => match s.get x with
  | some v => finish (.ret (some v))
  | none => fault

def enter (s : State) (arg : Header) : State := ⟨[(0,arg.loan)],s.live⟩
def resume (before after : State) (dst : Nat) (v : Header) : State :=
  {before with live := after.live}.put dst v

def debt (s : State) (v : Header) (i : Nat) :=
  if i < s.live.length then s.alive i else v.owner && i == v.root

def conforms (s t : State) (arg v : Header) : Bool :=
  t.alive v.root && (if v.owner then decide (s.live.length ≤ v.root) else v.root == arg.root) &&
    decide (s.live.length ≤ t.live.length) &&
    (List.range t.live.length).all fun i => t.alive i == debt s v i

theorem frame_exact {s t : State} {arg v : Header} (ok : conforms s t arg v) :
    t.alive v.root ∧ (v.owner → s.live.length ≤ v.root) ∧
    (v.owner = false → v.root = arg.root) ∧ ∀ i, t.alive i = debt s v i := by
  simp only [conforms, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, beq_iff_eq] at ok
  obtain ⟨⟨⟨live,source⟩,size⟩,all⟩ := ok
  refine ⟨live, fun h => by simpa [h] using source, fun h => by simpa [h] using source, ?_⟩
  intro i
  by_cases small : i < t.live.length
  · exact all i small
  have root : v.root < t.live.length := by
    apply Nat.lt_of_not_ge
    intro dead
    simp [State.alive, dead] at live
  have large := Nat.le_of_not_gt small
  have different : i ≠ v.root := by omega
  simp [State.alive, large, debt, Nat.le_trans size large, beq_eq_false_iff_ne.mpr different]

theorem caller_preserved {s t : State} {arg v : Header} (dst : Nat)
    (ok : conforms s t arg v) :
    (resume s t dst v).get dst = some v ∧
    (∀ i, i < s.live.length → (resume s t dst v).alive i = s.alive i) ∧
    (∀ i, s.live.length ≤ i → (resume s t dst v).alive i → v.owner ∧ i = v.root) := by
  have frame := (frame_exact ok).2.2.2
  refine ⟨by simp [resume,State.put,State.get], ?_, ?_⟩
  · intro i old
    change t.alive i = _
    simp [frame, debt, old]
  · intro i localId
    change t.alive i → _
    simp [frame i, debt, Nat.not_lt.mpr localId]

-- No annotation accepts either checked return kind. An explicit
-- contract commits the callee to the corresponding result on every exit.
def promised (kind : Option Bool) (v : Header) : Bool :=
  match kind with
  | none => true
  | some owns => v.owner == owns

def receive (kind : Option Bool) (s : State) (x : Nat) (arg : Header) (t : State) : Exit → Code
  | .ret (some v) =>
    if conforms s t arg v && promised kind v then restore (resume s t x v) .fall else fault
  | _ => fault

def call (kind : Option Bool) (dst arg : Nat) (body : Code) := select fun s => match s.get arg with
  | some v =>
    if s.alive v.root then
      bind (seq (restore (enter s v) .fall) body) (receive kind s dst v)
    else fault
  | none => fault

theorem callee_obligations {kind : Option Bool} {dst arg : Nat} {s : State} {body : Code} {k : Post}
    (ok : (call kind dst arg body).check s k) :
    ∃ v, s.get arg = some v ∧ s.alive v.root ∧
    ¬body.run (enter s v) none ∧
    ∀ t e, body.run (enter s v) (some (t,e)) →
      ∃ w, e = .ret (some w) ∧ (conforms s t v w ∧ promised kind w) ∧ k (resume s t dst w) .fall := by
  simp only [call,select,bind,seq,restore] at ok
  cases h : s.get arg with
  | none => simp [h,fault] at ok
  | some v =>
    cases live : s.alive v.root with
    | false => simp [h,live,fault] at ok
    | true =>
      simp [h,live] at ok
      refine ⟨v,rfl,live, fun bad => body.sound _ _ _ ok bad, ?_⟩
      intro t e run
      have taken := body.sound _ _ _ ok run
      cases e with
      | ret out =>
        cases out with
        | none => simp [holds,receive,fault] at taken
        | some w =>
          simp only [holds,receive] at taken
          split at taken
          next h => exact ⟨w,rfl,Bool.and_eq_true_iff.mp h,taken⟩
          next => contradiction
      | _ => simp [holds,receive,fault] at taken

-- A finite target table must be nonempty, and every selected implementation
-- must check against the very same caller continuation.
def dispatch : List Code → Code
  | [] => fault
  | [c] => c
  | c::d::rest => fork c (dispatch (d::rest))

theorem target_coverage (choices : List Code) (s : State) (k : Post)
    (ok : (dispatch choices).check s k) :
    choices ≠ [] ∧ ∀ c ∈ choices, ∀ r, c.run s r → holds k r := by
  induction choices with
  | nil => simp [dispatch,fault] at ok
  | cons c rest ih =>
    cases rest with
    | nil => exact ⟨by simp, by simp only [List.mem_singleton]; rintro f rfl r; exact f.sound s k r ok⟩
    | cons d ds =>
      rw [dispatch] at ok
      obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
      refine ⟨by simp, fun f mem r run => ?_⟩
      rcases List.mem_cons.mp mem with rfl|h
      · exact f.sound _ _ _ first run
      · exact (ih last).2 f h r run

end VetFlow

namespace VetOwnership

-- Contract leaves are in resolved parameter/field order. Products must
-- agree in shape, and a borrowing leaf cannot have an empty origin set.
def refinesCheck : Results → Results → Bool
  | .scalar, .scalar => true
  | .owner a, .owner b => a == b
  | .loan actual, .loan allowed =>
    !actual.isEmpty && actual.all fun i => allowed.contains i
  | .pair a b, .pair x y => refinesCheck a x && refinesCheck b y
  | _, _ => false

theorem checked_refinement {a b : Results} (ok : refinesCheck a b) : Refines a b := by
  induction a generalizing b with
  | scalar => cases b <;> simp [refinesCheck] at ok; exact .scalar
  | owner i =>
    cases b <;> simp [refinesCheck] at ok
    subst_vars
    exact .owner _
  | loan roots =>
    cases b <;> simp [refinesCheck] at ok
    exact .loan _ _ ok.2
  | pair l r ih jh =>
    cases b <;> simp [refinesCheck] at ok
    exact .pair (ih ok.1) (jh ok.2)

def specialize (f : Nat → Nat) : Results → Results
  | .scalar => .scalar
  | .owner i => .owner (f i)
  | .loan xs => .loan (xs.map f)
  | .pair a b => .pair (specialize f a) (specialize f b)

theorem specialized_refinement {a b : Results} (f : Nat → Nat)
    (ok : Refines a b) : Refines (specialize f a) (specialize f b) := by
  induction ok with
  | scalar => exact .scalar
  | owner => exact .owner _
  | loan xs ys sub =>
    apply Refines.loan
    intro x h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    exact List.mem_map.mpr ⟨y,sub y hy,rfl⟩
  | pair _ _ l r => exact .pair l r

-- Distinct formals can become aliases. Check owner uniqueness on the
-- instantiated interface, not just the polymorphic declaration.
theorem specialize_callback {a b : Results} (h : Heap) (f : Nat → Nat)
    (target : refinesCheck a b) (live : (specialize f b).live h)
    (distinct : (specialize f b).owners.Nodup) :
    (specialize f a).live h ∧ (specialize f a).owners.Nodup ∧
    (specialize f a).owners = (specialize f b).owners := by
  obtain ⟨same,alive,unique⟩ :=
    interface_preserves_results h (specialized_refinement f (checked_refinement target))
  exact ⟨alive live, unique distinct, same⟩

end VetOwnership
