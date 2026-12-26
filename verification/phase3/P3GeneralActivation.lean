import P3GeneralJoint

/- A connected sequence of heaps is only a consistency check. Source
   observations come from the actual transition relation. In particular
   a witness may neither skip an inconvenient return nor splice in the
   continuation from a different exit of the same procedure. -/
namespace Production.Standard.General.Agreement.Activation
open PartC History Lifetime
set_option autoImplicit false
variable {m : Flow.Machine}

structure Key where
  call : Site
  serial : Nat
  deriving DecidableEq

-- End at the first matching marker. An exit in a recursive activation
-- at the same call site is not an exit of the surrounding activation.
inductive Until (paths : Resolve m) (marker : Flow.Config m → Prop) :
    Flow.Config m → List Row → Flow.Config m → Prop where
  | stop {q} : marker q → Until paths marker q [] q
  | step {q e xs k} : ¬marker q → Flow.Tried m q e →
      (∀ a, e.access = some a → Vetting.legal q.1 a) →
      Until paths marker e.after xs k → Until paths marker q (row paths q e :: xs) k

theorem runs {paths : Resolve m} {marker q xs k}
    (u : Until paths marker q xs k) : Segment paths q xs k ∧ marker k := by
  induction u with
  | stop hit => exact ⟨.done _,hit⟩
  | step _ tried legal _ ih => exact ⟨.more tried legal ih.1,ih.2⟩

theorem cannotSkip {paths : Resolve m} {marker q x xs k}
    (hit : marker q) : ¬Until paths marker q (x::xs) k := by
  intro u
  cases u with | step miss => exact miss hit

-- The same projection is used on all paths. Both endpoint states are
-- needed to read initial and final container contents. The flag slot
-- is instantiated in the callee activation before matching a guard.
structure Scope (m : Flow.Machine) where
  paths : Resolve m
  starts : Flow.Config m → Prop
  entered : Flow.Config m → Option Key
  returned : Flow.Config m → Option Key
  inputs : Flow.Config m → Flow.Config m → List Argument
  outputs : Flow.Config m → List (Contracts.Component × AccessPath)
  flag : Flow.Config m → Option (Callee × String × Nat × Bool)

def result (key : Key) (actual : Option (Callee × String × Nat × Bool)) :=
  actual.map fun (binder,name,revision,value) =>
    Outcome.mk key.call key.serial (slot binder false key.serial) name revision value

def observe (s : Scope m) (id : Key) (q t : Flow.Config m) (xs ys : List Row) : Frame :=
  ⟨q.1,t.1,xs,ys,result id (s.flag t),s.inputs q t,s.outputs t⟩

structure Run (s : Scope m) (id : Key) (q t k : Flow.Config m) (xs ys : List Row) : Prop where
  reached : ∃ prefixSites, Vetting.Reach (Flow.fromStarts m s.starts) q prefixSites
  entry : s.entered q = some id
  body : Until s.paths (fun p => s.returned p = some id) q xs t
  later : Segment s.paths t ys k

variable {s : Scope m} {id : Key} {q t k : Flow.Config m} {xs ys : List Row}

theorem endpoints (r : Run s id q t k xs ys) :
    s.returned t = some id ∧ connected q.1 xs ∧ finish q.1 xs = t.1 ∧
    connected t.1 ys ∧ finish t.1 ys = k.1 := by
  obtain ⟨body,ends⟩ := runs r.body
  exact ⟨ends,(chain body).1,(chain body).2,chain r.later⟩

theorem visited (r : Run s id q t k xs ys) :
    ∃ sites, Vetting.Reach (Flow.fromStarts m s.starts) k sites := by
  obtain ⟨_,start⟩ := r.reached
  exact ⟨_,reachable r.later (reachable (runs r.body).1 start)⟩

theorem issued {o : Outcome} (eq : (observe s id q t xs ys).flag = some o) :
    o.call = id.call ∧ o.activation = id.serial ∧ o.result.life = .local id.serial := by
  obtain ⟨⟨_,_,_,_⟩,_,rfl⟩ := Option.map_eq_some_iff.mp eq
  exact ⟨rfl,rfl,rfl⟩

-- The implication is intentional. An unrelated contract with unreachable
-- inputs cannot supply a witness of execution or of project safety.
def instanceOf (s : Scope m) (f : Frame) : Prop :=
  ∃ id q t k xs ys, Run s id q t k xs ys ∧ f = observe s id q t xs ys

theorem requirements {i cs summary} (ok : Agreement.check i cs (instanceOf s))
    (resolved : Contracts.resolve i cs = some summary)
    (r : Run s id q t k xs ys) : Holds summary (observe s id q t xs ys) :=
  onEveryExit ok resolved ⟨id,q,t,k,xs,ys,r,rfl⟩

theorem attempted (r : Run s id q t k xs ys)
    (safe : Vetting.Safe (Flow.fromStarts m s.starts)) {e} (next : Flow.Tried m k e)
    {a} (op : e.access = some a) : Vetting.legal k.1 a := by
  obtain ⟨_,hit⟩ := visited r
  exact safe.2 _ _ hit e.site a e.after ⟨e,next,rfl,op,rfl⟩

end Production.Standard.General.Agreement.Activation
