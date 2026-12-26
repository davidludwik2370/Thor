import P3GeneralControl

namespace Production.Standard.General.Control
open PartC
set_option autoImplicit false
variable {α : Type} {p : Project α}

-- Proofs quantify over a real continuation, not execution of a child
-- from a reset heap or an empty frame stack. The serial is threaded too.
def config (p : Project α) (h : Heap) (t : Term α) (fs : List (Frame α)) (n : Nat) :
    Flow.Config p.machine := (h,State.mk t fs n)

def Runs (p : Project α) (t : Term α) (h : Heap) (n : Nat) (effects : List Effect)
    (r : Exit α) (k : Heap) (last : Nat) :=
  ∀ fs, Steps (Flow.motion p.machine) (config p h t fs n) effects
    (config p k (.finish r) fs last)

theorem silent {s next : State α} (h : Heap)
    (tick : step p.table p.encode s 0 = .advance none none next) :
    Flow.motion p.machine (h,s) (.advance none (h,next)) := by
  refine ⟨⟨none,none,none,h,next⟩,⟨0,?_⟩,?_,rfl,rfl⟩
  · change Flow.perform p.machine h (step p.table p.encode s 0) = _
    rw [tick]
    rfl
  · intro a bad
    contradiction

theorem finish (r : Exit α) (h n) : Runs p (.finish r) h n [] r h n :=
  fun _ => .nil _

theorem event (site : Site) (out : Effect) (h n) :
    Runs p (.action (.advance site out skip)) h n [out] (.normal []) h n := by
  intro fs
  refine .cons (out := some out) ?_ (.nil _)
  refine ⟨⟨site,none,out,h,State.mk skip fs n⟩,⟨0,rfl⟩,?_,rfl,rfl⟩
  intro a bad
  contradiction

theorem bind {a h n xs vs k j r ys t l} {b : List α → Term α}
    (left : Runs p a h n xs (.normal vs) k j) (right : Runs p (b vs) k j ys r t l) :
    Runs p (.bind a b) h n (xs ++ ys) r t l := by
  intro fs
  have pop : Steps (Flow.motion p.machine)
      (config p k (.finish (.normal vs)) (.thenDo b::fs) j) ys
      (config p t (.finish r) fs l) :=
    .cons (out := none) (silent _ rfl) (right _)
  exact .cons (out := none) (silent _ rfl) (stepsTrans (left _) pop)

theorem escape {a h n xs r k j} (left : Runs p a h n xs r k j)
    (escaping : ∀ vs, r ≠ .normal vs) (b : List α → Term α) :
    Runs p (.bind a b) h n xs r k j := by
  intro fs
  have pop : Steps (Flow.motion p.machine) (config p k (.finish r) (.thenDo b::fs) j) []
      (config p k (.finish r) fs j) := by
    cases r with
    | normal => exact (escaping _ rfl).elim
    | _ => exact .cons (out := none) (silent _ rfl) (.nil _)
  have run := stepsTrans (left _) pop
  rw [List.append_nil] at run
  exact .cons (out := none) (silent _ rfl) run

theorem unwind {body h n xs r k j ys t l vs} {d : Option Site → Term α}
    (work : Runs p body h n xs r k j)
    (delay : Runs p (d r.place) k j ys (.normal vs) t l) :
    Runs p (.ensure body d) h n (xs ++ ys) r t l := by
  intro fs
  have restore : Steps (Flow.motion p.machine) (config p t (.finish (.normal vs)) (.saved r::fs) l)
      [] (config p t (.finish r) fs l) := .cons (out := none) (silent _ rfl) (.nil _)
  have tail := stepsTrans (delay _) restore
  rw [List.append_nil] at tail
  have run : Steps (Flow.motion p.machine) (config p k (.finish r) (.unwind d::fs) j) ys
      (config p t (.finish r) fs l) := .cons (out := none) (silent _ rfl) tail
  exact .cons (out := none) (silent _ rfl) (stepsTrans (work _) run)

theorem handle {a h n xs r k j ys s t l} {b : Exit α → Term α}
    (body : Runs p a h n xs r k j) (rest : Runs p (b r) k j ys s t l) :
    Runs p (.handle a b) h n (xs ++ ys) s t l := by
  intro fs
  have pop : Steps (Flow.motion p.machine) (config p k (.finish r) (.resume b::fs) j) ys
      (config p t (.finish s) fs l) :=
    .cons (out := none) (silent _ rfl) (rest _)
  exact .cons (out := none) (silent _ rfl) (stepsTrans (body _) pop)

theorem invoke {key body site args h n xs pos vs k j} (found : p.table key = some body)
    (callee : Runs p (body site args n) h (n+1) xs (.ret pos vs) k j) :
    Runs p (.call key site args) h n xs (.normal vs) k j := by
  intro fs
  have endCall : Steps (Flow.motion p.machine) (config p k (.finish (.ret pos vs)) (.caller::fs) j)
      [] (config p k (values vs) fs j) := .cons (out := none) (silent _ rfl) (.nil _)
  have run := stepsTrans (callee _) endCall
  rw [List.append_nil] at run
  refine .cons (out := none) (silent _ ?_) run
  simp [step,found]

theorem activation {f : Nat → Term α} {h n xs r k j}
    (child : Runs p (f n) h (n+1) xs r k j) : Runs p (.fresh f) h n xs r k j :=
  fun fs => .cons (out := none) (silent _ rfl) (child fs)

theorem trapStops (p : Project α) (site : Site) (why : String) (h fs n) :
    Flow.motion p.machine (config p h (trap site why) fs n)
      (.halt (.trapped site why) h.shared) := ⟨rfl,0,rfl⟩

end Production.Standard.General.Control
