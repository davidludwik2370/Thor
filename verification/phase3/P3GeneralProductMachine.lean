import P3GeneralProductSlotOps

namespace Production.Standard.General.History.SourcePlace.Calls.Products
open PartC Control Lifetime Resolved General.Reference
open Contracts (Component Summary Demand Promise)
set_option autoImplicit false

-- The evaluator passes a completed product to the next subterm.
-- Effects always pass through the ordinary control machine. Operand
-- order is independent of the layout order chosen after evaluation.
mutual
def evaluate (p : Program) (d : Ports) : Core.Expr → Task
  | .name key => fun env s _ more => single s more (Resolved.read env key)
  | .literal (.data x) => fun _ s _ more =>
    answer ((Replay.scalar x).map Object.atom) (receive s more)
  | .list xs => series p d xs
  | .direct site callee args => fun env s ret more =>
    series p d args env s ret fun after vs =>
      match vs.mapM Operand.material with
      | some raw => call p site callee raw (receive after more)
      | none => malformed "nonmaterial argument"
  | .primitive site op args => fun env s ret more =>
    series p d args env s ret fun after vs => operate d.catalogue site op after vs more
  | .assign site lhs rhs => fun env s ret more =>
    series p d lhs env s ret fun destState dest =>
      series p d rhs env destState ret fun valueState vs =>
        store d.catalogue site dest vs valueState fun next => more next []
  | .local keys init body => fun env s ret more =>
    evaluate p d init env s ret fun after vs =>
      localBody d.catalogue env keys vs (evaluate p d body) after ret more
  | .thenDo first rest => fun env s ret more =>
    evaluate p d first env s ret fun after _ => evaluate p d rest env after ret more
  | .conditional test yes no => fun env s ret more =>
    evaluate p d test env s ret fun after => fun
      | [.value (.atom (.flag true))] => evaluate p d yes env after ret more
      | [.value (.atom (.flag false))] => evaluate p d no env after ret more
      | _ => malformed "non-boolean condition"
  | .ensure body cleanup => unwind (evaluate p d body) (evaluate p d cleanup)
  | .ret site args => fun env s ret _ =>
    series p d args env s ret fun after vs => ret after site vs
  | .namedReturn site lhs rhs => fun env s ret _ =>
    series p d lhs env s ret fun destState dest =>
      series p d rhs env destState ret fun after vs =>
        save d.catalogue site dest vs after ret
  | .trapAt site why => fun _ _ _ _ => trap site why
  | _ => fun _ _ _ _ => malformed "outside product evaluation"
def series (p : Program) (d : Ports) : List Core.Expr → Task
  | [] => fun _ s _ more => more s []
  | x::xs => fun env s ret more =>
    evaluate p d x env s ret fun after first =>
      series p d xs env after ret fun final rest => more final (first ++ rest)
end

def frameAt (d : Ports) (n : Nat) (args : List Datum) : Option (Places × Env Object) := do
  let vs ← enter d n args
  let places ← placed d.inputs vs
  let xs ← unpack d.catalogue d.arguments vs
  guard (xs.length == d.arguments.length)
  return (places,(d.arguments.zip xs).map fun (a,x) => (slot (a.binder,d.callee.2) false n,x))

-- Freeze the result expressions before cleanup, then perform the
-- handoff only on normal return from the entire activation.
def body (p : Program) (u : UnitDef) : Body Datum := fun _ args n =>
  match frameAt u.ports n args,outputsAt u.ports n with
  | some (xs,env),some (slots,initial) =>
    let inputs := env.map fun (key,v) => (key,Operand.value v)
    .handle (evaluate p u.ports u.decl.body (slots ++ inputs) initial (publish u.ports) endBlock) fun
      | .ret site vs => deliver u.ports n xs site vs
      | other => .finish other
  | _,_ => malformed "unexpected call frame"

def project (p : Program) : Project Datum where
  pointerBytes := 8
  positive := by decide
  table key := (choose p key).map (body p)
  entry
    | .start .. => some (.bind (.call p.root p.root.1 []) fun out =>
        if out.isEmpty then skip else malformed "main returned values")
    | .invoke .. => none
  encode _ := []

def beginAt (p : Program) :=
  config (project p) (Authority.enter Literal.initial [])
    (.bind (.call p.root p.root.1 []) fun out =>
      if out.isEmpty then skip else malformed "main returned values") [] 0

theorem reached (p : Program) : Flow.Entry (project p).machine (beginAt p) :=
  ⟨[],[],Flow.emptyInput,rfl⟩

theorem sourceBody {p key run} (ok : (project p).table key = some run) :
    ∃ u ∈ p.units, u.ports.callee = key ∧ run = body p u ∧
      ∀ v ∈ p.units, v.ports.callee = key → v = u := by
  obtain ⟨u,found,rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨mem,same,only⟩ := unique found
  exact ⟨u,mem,same,rfl,only⟩

namespace Handoff

-- A transfer updates exactly one ledger entry. The before/after heaps
-- here are the heaps used by Flow.motion, including any earlier cleanup.
private theorem elsewhere {k r : PartC.Ref} (ne : k ≠ r) (n : Nat)
    (xs : List (PartC.Ref × Nat)) :
    List.lookup k ((r,n)::xs.filter (·.1 != r)) = List.lookup k xs := by
  simp only [List.lookup_cons,show (k == r) = false from beq_eq_false_iff_ne.mpr ne]
  change List.lookup k (xs.filter (·.1 != r)) = _
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    by_cases eq : a = r
    · simp [eq,beq_eq_false_iff_ne.mpr ne,ih,List.lookup_cons]
    · simp [eq,List.lookup_cons,ih]

private theorem issue {t} (x : Held t) :
    ∃ y, Replay.successor x (Flow.successor (route x).allocation x.ticket) = some y := by
  unfold Replay.successor
  have width : (route x).allocation.size = t.width :=
    x.place.capture.size
  simp [guard,width,Flow.successor]

private theorem moveOnce {t} (q : Project Datum) (x : Held t) (p : Site)
    (h : Heap) (n : Nat) (cont : Window → Replay.Code) (vs : List Datum)
    (owns : (route x).allocation.owner = some x.ticket)
    (live : (route x).release h)
    (resume : cont (Flow.successor (route x).allocation x.ticket) = values vs) :
    Control.Runs q (move x p cont) h n [] (.normal vs)
      (Flow.reissue h (route x).allocation.base x.ticket) n := by
  intro fs
  let next := State.mk (cont (Flow.successor (route x).allocation x.ticket)) fs n
  let new := Flow.reissue h (route x).allocation.base x.ticket
  have step : Flow.motion q.machine (config q h (move x p cont) fs n)
      (.advance none (new,next)) := by
    refine ⟨⟨some p,some (.transfer (route x).allocation),none,new,next⟩,⟨0,?_⟩,?_,rfl,rfl⟩
    · change Sum.inr (Flow.Move.mk (m:=q.machine) (some p) (some (.transfer (route x).allocation)) none
        ((Flow.reissue h (route x).allocation.base ((route x).allocation.owner.getD 0)),
        (State.mk (cont (Flow.successor (route x).allocation ((route x).allocation.owner.getD 0))) fs n))) = _
      rw [owns]
      rfl
    · intro a found _
      cases found
      exact live.2
  refine .cons (out := none) step ?_
  simp only [next,resume]
  exact .nil _

-- One product of two slices, after a normal return. No choice of
-- allocation identity is supplied by the consumer of the theorem.
theorem publishPair {t u : Representation Ground} {i j : Nat}
    (v : Held (extent t i)) (x : Held (extent u j))
    (d : Ports) (n : Nat) (args : Places) (p : Site) (a b : Leaf)
    (layout : d.outputs = [a,b])
    (types : valid (d.outputs.map (·.column)) [.slice t i v,.slice u j x])
    (sliceA : a.column.slice) (sliceB : b.column.slice)
    (mutableB : (b.column.type == .protectedSlice) = false)
    (one two : Promise) (choices : List Component)
    (left : d.summary.returns.filter (·.result == a.label) = [one])
    (right : d.summary.returns.filter (·.result == b.label) = [two])
    (borrowed : one.origin = .view choices) (owned : two.origin = .owned)
    (source : AccessPath) (key : Component)
    (member : (key,source) ∈ args) (allows : key ∈ choices)
    (fromParent : Replay.fromInput source (route (Replay.asView v)))
    (take : inherited d args (route x))
    (owns : (route x).allocation.owner = some x.ticket)
    (base : Production.origin (route x).allocation.base = (route x).allocation.base)
    (q : Project Datum) (h : Heap) (clock : Nat)
    (live : (route x).release h)
    (current : (route v).current h)
    (separate : Production.origin (route v).allocation.base ≠ (route x).allocation.base) :
    let after := Flow.reissue h (route x).allocation.base x.ticket
    let view := bindRef (Replay.asView v) (a.home d.callee n) (a.column.type == .protectedSlice)
    ∃ owner : Held (extent u j),
      Control.Runs q (deliver d n args p [.slice t i v,.slice u j x]) h clock []
        (.ret p [.slice t i view,.slice u j owner]) after clock ∧
      (route view).current after ∧ (route view).allocation.owner = none ∧
      (route view).allocation.base = (route v).allocation.base ∧
      (route view).allocation.size = (route v).allocation.size ∧
      (route view).descends source.localSlot ∧
      (route owner).current after ∧ (route owner).allocation.base = (route x).allocation.base ∧
      (route owner).epoch = some (x.ticket+1) ∧
      ∀ old : AccessPath, Production.origin old.allocation.base = (route x).allocation.base →
        old.epoch = some x.ticket → ¬old.current after := by
  obtain ⟨y,issued⟩ := issue x
  let next := bindRef y (b.home d.callee n) false
  let first := bindRef (Replay.asView v) (a.home d.callee n) (a.column.type == .protectedSlice)
  have parent : args.any (fun z => choices.contains z.1 && Replay.fromInput z.2 (route (Replay.asView v))) :=
    List.any_eq_true.mpr ⟨(key,source),member,by simp [allows,fromParent]⟩
  have fst : give d n args p a (.slice t i v) = values [.slice t i first] := by
    simp [give,sliceA,left,borrowed,first,rebind]
    split
    · rfl
    · contradiction
  have snd : Control.Runs q (give d n args p b (.slice u j x)) h clock []
      (.normal [.slice u j next]) (Flow.reissue h (route x).allocation.base x.ticket) clock := by
    simp [give,sliceB,right,owned,owns,mutableB,take,Id.run]
    apply moveOnce q x p h clock _ _ owns live
    simp [issued,next,rebind]
  have same := Replay.transferred issued
  refine ⟨next,?_,?_,rfl,rfl,rfl,earlier (Replay.subregion fromParent).1 _ _,
    (Replay.currentOnly issued base h).1,same.2.1,same.2.2.1,fun _ root ticket => expired root ticket h⟩
  · unfold deliver
    simp only [types,↓reduceIte]
    rw [layout]
    simp only [List.zip_cons_cons,List.zip_nil_left,List.map_cons,List.map_nil,fst]
    have both : Arguments q [values [.slice t i first], give d n args p b (.slice u j x)]
        h clock [] [[.slice t i first],[.slice u j next]]
        (Flow.reissue h (route x).allocation.base x.ticket) clock :=
      .next (Control.finish _ _ _) (.next snd (.empty _ _))
    exact Control.bind (b := fun xs => .finish (.ret p xs)) both.done (Control.finish _ _ _)
  · change (Flow.reissue h (route x).allocation.base x.ticket).shared.owners.lookup
        (Production.origin (route v).allocation.base) = (route v).epoch
    exact (elsewhere separate _ h.shared.owners).trans current

-- Apply the rule to a real activation. The execution premise ends at
-- the callee return, after its registered cleanups, before publication.
theorem fromFrame {t u : Representation Ground} {i j : Nat}
    (v : Held (extent t i)) (x : Held (extent u j))
    (d : Ports) (n : Nat) (args : Places) (p : Site) (a b : Leaf)
    (layout : d.outputs = [a,b])
    (types : valid (d.outputs.map (·.column)) [.slice t i v,.slice u j x])
    (sliceA : a.column.slice) (sliceB : b.column.slice)
    (mutableB : (b.column.type == .protectedSlice) = false)
    (one two : Promise) (choices : List Component)
    (left : d.summary.returns.filter (·.result == a.label) = [one])
    (right : d.summary.returns.filter (·.result == b.label) = [two])
    (borrowed : one.origin = .view choices) (owned : two.origin = .owned)
    (source : AccessPath) (key : Component)
    (member : (key,source) ∈ args) (allows : key ∈ choices)
    (fromParent : Replay.fromInput source (route (Replay.asView v)))
    (take : inherited d args (route x))
    (owns : (route x).allocation.owner = some x.ticket)
    (base : Production.origin (route x).allocation.base = (route x).allocation.base)
    (q : Project Datum) (h : Heap) (clock : Nat)
    (program : Program) (unit : UnitDef) (actual : List Datum)
    {env slots initial} (same : unit.ports = d)
    (entered : frameAt d n actual = some (args,env))
    (results : outputsAt d n = some (slots,initial))
    (start : Heap) (trace : List Effect)
    (returned : Control.Runs q
      (evaluate program d unit.decl.body
        (slots ++ env.map fun (k,z) => (k,Operand.value z)) initial (publish d) endBlock)
      start n trace (.ret p [.slice t i v,.slice u j x]) h clock)
    (live : (route x).release h)
    (current : (route v).current h)
    (separate : Production.origin (route v).allocation.base ≠ (route x).allocation.base) :
    let after := Flow.reissue h (route x).allocation.base x.ticket
    let view := bindRef (Replay.asView v) (a.home d.callee n) (a.column.type == .protectedSlice)
    ∃ owner : Held (extent u j),
      Control.Runs q (body program unit p actual n) start n trace
        (.ret p [.slice t i view,.slice u j owner]) after clock ∧
      (route view).current after ∧ (route view).allocation.owner = none ∧
      (route view).allocation.base = (route v).allocation.base ∧
      (route view).allocation.size = (route v).allocation.size ∧
      (route view).descends source.localSlot ∧
      (route owner).current after ∧ (route owner).allocation.base = (route x).allocation.base ∧
      (route owner).epoch = some (x.ticket+1) ∧
      ∀ old : AccessPath, Production.origin old.allocation.base = (route x).allocation.base →
        old.epoch = some x.ticket → ¬old.current after := by
  obtain ⟨owner,run,rest⟩ := publishPair v x d n args p a b layout types sliceA sliceB
    mutableB one two choices left right borrowed owned source key member allows fromParent
    take owns base q h clock live current separate
  refine ⟨owner,?_,rest⟩
  simp only [body,same,entered,results]
  simpa only [List.append_nil] using Control.handle
    (b := fun
      | .ret site vs => deliver d n args site vs
      | other => .finish other) returned run

end Handoff

end Production.Standard.General.History.SourcePlace.Calls.Products
