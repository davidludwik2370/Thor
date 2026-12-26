import ThorPermitOwners

/- Resolved ownership paths. A deferred registration holds the action
   resolved at execution (including any late-bound result slot). Abrupt
   nonreturning paths still owe their entire executed prefix. -/
namespace ThorPermitFlow
open ThorPermitAccess (Use Shapes Reason inspect Lawful fields)
open ThorPermitOwners
open ThorPermitContract (Interface Env Exit admit owned transfers)
open ThorTyped (Site)
open ThorRegions (Heap Ref)
set_option maxHeartbeats 3000000
abbrev Issue := ThorPermitAccess.Error

structure Context where
  pureFn : Bool
  shape : Shapes
  heap : Heap
  env : Env
  contract : Interface

def promotes (a : Interface) : Bool := a.outputs.any fun o => decide (o = .owned)

def signature (pureFn : Bool) (a : Interface) : Bool :=
  a.valid && (!pureFn || (a.inputs.all (fun x => decide (x.2 = .read)) &&
    a.outputs.all fun o => decide (o = .owned)))

inductive InputOp where
  | touch (index : Nat) (write : Bool)
  | release
  | handoff
  | install (d : Nat)
  deriving DecidableEq

inductive Effect where
  | argument (id : Nat) (action : InputOp)
  | localOp (a : Action)
  | access (u : Use)
  | external
  | assign (value : Returned)

structure Op where
  site : Site
  effect : Effect

structure Frame where
  stock : State := {}
  result : Returned := .scalar
  deriving DecidableEq

def vacant (h : Heap) : Action → Bool
  | .acquire i .. => !(h i).live && (h i).epoch == 0
  | _ => true

def advance (c : Context) (f : Frame) (op : Op) : Except Issue Frame :=
  match op.effect with
  | .argument .. => .ok f
  | .localOp a =>
    if !vacant c.heap a then .error ⟨op.site,op.site,.duplicate⟩ else
    match step f.stock a with
    | some t => .ok {f with stock := t}
    | none => .error ⟨op.site,op.site,match a with
        | .use .. => .expired
        | .acquire .. => .duplicate
        | _ => .owned⟩
  | .access u => match inspect c.pureFn (fields false c.shape) c.heap u with
    | none => .ok f
    | some e => .error e
  | .external => if c.pureFn then .error ⟨op.site,op.site,.effect⟩ else .ok f
  | .assign v => .ok {f with result := v}

-- Erase static restrictions. Target actions still use the
-- storage semantics of the owner machine.
inductive Code where
  | through (id : Nat) (action : InputOp)
  | perform (a : Raw)
  | result (value : Returned)
  | observe (v : Ref) (k : ThorLocalAccess.UseKind)
  | external

def emit (x : Op) : Code :=
  match x.effect with
  | .argument i a => .through i a
  | .localOp a => .perform (lower a)
  | .assign r => .result r
  | .access u => .observe u.ref u.kind
  | .external => .external

def execute (f : Frame) : Code → Option Frame
  | .perform a => (target f.stock a).map fun t => {f with stock := t}
  | .result r => some {f with result := r}
  | .through .. | .observe .. | .external => some f

theorem operation {c f op g} (inv : Good f.stock) (ok : advance c f op = .ok g) :
    Good g.stock ∧ execute f (emit op) = some g ∧
    (∀ u, op.effect = .access u → Lawful c.pureFn (fields true c.shape) c.heap u) ∧
    (op.effect = .external → c.pureFn = false) := by
  cases k : op.effect with
  | argument i a =>
    simp [advance,k] at ok; subst g
    simp [emit,k,execute,inv]
  | localOp a =>
    cases available : vacant c.heap a <;> cases h : step f.stock a <;>
      simp [advance,k,available,h] at ok
    subst g
    exact ⟨preservation inv h,by simp [emit,k,execute,erased inv h],by simp,by simp⟩
  | access u =>
    cases h : inspect c.pureFn (fields false c.shape) c.heap u <;> simp [advance,k,h] at ok
    subst g
    simp [emit,k,execute,inv,ThorPermitAccess.layout,(ThorPermitAccess.exact ..).mp h]
  | external =>
    cases p : c.pureFn <;> simp [advance,k,p] at ok
    subst g; simp [emit,k,execute,inv]
  | assign r =>
    simp [advance,k] at ok; subst g
    simp [emit,k,execute,inv]

def check (c : Context) : Frame → List Op → Except Issue Frame
  | f,[] => .ok f
  | f,x::xs => match advance c f x with
    | .error e => .error e
    | .ok g => check c g xs

def run : Frame → List Code → Option Frame
  | f,[] => some f
  | f,x::xs => execute f x >>= fun g => run g xs

theorem actions {c f ops g} (inv : Good f.stock) (ok : check c f ops = .ok g) :
    Good g.stock ∧ run f (ops.map emit) = some g ∧
    (∀ op ∈ ops, ∀ u, op.effect = .access u → Lawful c.pureFn (fields true c.shape) c.heap u) ∧
    (∀ op ∈ ops, op.effect = .external → c.pureFn = false) := by
  induction ops generalizing f with
  | nil => cases ok; exact ⟨inv,rfl,by simp,by simp⟩
  | cons x xs ih =>
    cases first : advance c f x with
    | error => simp [check,first] at ok
    | ok t =>
      obtain ⟨good,got,use,ext⟩ := operation inv first
      simp only [check,first] at ok
      obtain ⟨last,trace,us,es⟩ := ih good ok
      refine ⟨last,by simp [run,got,trace],?_,?_⟩
      · intro op mem
        rcases List.mem_cons.mp mem with rfl | h
        · exact use
        · exact us _ h
      · intro op mem
        rcases List.mem_cons.mp mem with rfl | h
        · exact ext
        · exact es _ h

inductive Path where
  | now (x : Op) (tail : Path)
  | later (x : Op) (tail : Path)
  | leave (site : Site) (z : Exit)
  | stop (args : List ThorPermitContract.Line)

def normal : Path → Option (Site × Exit)
  | .now _ p | .later _ p => normal p
  | .leave s z => some (s,z)
  | .stop _ => none

def order : Path → List Op
  | .now x p => x :: order p
  | .later x p => if (normal p).isSome then order p ++ [x] else order p
  | .leave .. | .stop _ => []

def schedule : Path → List Code → List Code
  | .now x p,fs => emit x :: schedule p fs
  | .later x p,fs => schedule p (emit x :: fs)
  | .leave ..,fs => fs
  | .stop _,_ => []

theorem lifo (p fs) :
    schedule p fs = (order p).map emit ++ if (normal p).isSome then fs else [] := by
  induction p generalizing fs with
  | now x p ih => simp [schedule,order,normal,ih]; rfl
  | later x p ih => cases h : normal p <;> simp [schedule,order,normal,ih,h]
  | leave | stop => simp [schedule,order,normal]

def lines : Path → List ThorPermitContract.Line
  | .now _ p | .later _ p => lines p
  | .leave _ z => z.args
  | .stop xs => xs

def effect : Code → Option (Nat × InputOp)
  | .through i a => some (i,a)
  | _ => none

def projection (i : Nat) (ops : List (Nat × InputOp)) :=
  ops.filterMap fun x => if i == x.1 then some x.2 else none

def expected (x : ThorPermitContract.Line) : List InputOp :=
  x.touches.map (fun (i,w) => .touch i w) ++ match x.finish with
    | .retain => []
    | .release => [.release]
    | .result => [.handoff]
    | .store d => [.install d]

-- Check the exact event sequence for each formal. In particular a
-- transfer must occur once, after the last use, on the claimed path.
def effects (p : Path) :=
  let ops := ((order p).map emit).filterMap effect
  ops.all (fun x => (lines p).any fun y => x.1 == y.formal) &&
    (lines p).all fun x => decide (projection x.formal ops = expected x)

theorem agreement {p} (ok : effects p) :
    let target := (schedule p []).filterMap effect
    (∀ a ∈ target, ∃ x ∈ lines p, a.1 = x.formal) ∧
    (∀ x ∈ lines p, projection x.formal target = expected x) := by
  have eq : schedule p [] = (order p).map emit := by simp [lifo]
  simpa only [effects,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,beq_iff_eq,
    decide_eq_true_eq,eq] using ok

-- At a trap or divergent prefix check every executed argument access.
-- Do not impose the normal-return postcondition or execute pending cleanup.
def prefixOK (c : Context) (p : Path) :=
  match normal p with
  | some _ => true
  | none =>
    let xs : List ThorPermitContract.Line := lines p
    decide (xs.map (fun x : ThorPermitContract.Line => (x.formal,x.perm)) = c.contract.inputs) &&
    xs.all fun x : ThorPermitContract.Line =>
      let i := ThorPermitContract.input c.env xs x
      ThorContracts.permits c.heap i x.perm &&
      (x.touches.all fun (n,w) => decide (n < x.ref.size) && (!w || decide (x.perm ≠ ThorContracts.Permission.read))) &&
      match x.finish with
      | .retain => true
      | e => ThorContracts.matchesEnd false e x.perm || ThorContracts.matchesEnd true e x.perm

-- Contracts record ALL owned result fields. The tickets passed out of
-- scratch must be exactly those fields that did not come from .take.
def required (z : Exit) :=
  (owned z.results).filter (fun v => decide (v ∉ transfers z.args))

def virgin (h : Heap) (v : Ref) :=
  !(h v.slot).live && (h v.slot).epoch == 0 && v.base == 0 && v.writable

def fitsReturn (c : Context) (g : Frame) (z : Exit) (vs : List Ref) :=
  route c.pureFn g.stock.issued [] vs (required z) &&
  (required z).all (virgin c.heap) && admit c.heap c.env c.contract (required z) z

def finish (c : Context) (g : Frame) (p : Site) (z : Exit) : Option Issue :=
  match collect g.stock g.result with
  | none => some ⟨p,p,.owned⟩
  | some (vs,_) =>
    if ¬ ((required z).map Ref.slot).Nodup then some ⟨p,p,.duplicate⟩
    else if !fitsReturn c g z vs then some ⟨p,p,.contract⟩
    else if c.pureFn then
      match due g.stock vs with
      | some b => some ⟨b.named.getD p,p,.outstanding⟩
      | none => none
    else none

def Closed (c : Context) (g : Frame) (z : Exit) : Prop :=
  ∃ vs t, Realizes g.stock g.result vs t ∧ ((required z).map Ref.slot).Nodup ∧
    route c.pureFn g.stock.issued [] vs (required z) ∧
    admit c.heap c.env c.contract (required z) z ∧
    (c.pureFn → due g.stock vs = none) ∧ ∀ v ∈ required z, virgin c.heap v

theorem closure {c g p z} (inv : Good g.stock) :
    finish c g p z = none ↔ Closed c g z := by
  unfold Closed finish
  simp only [← reads inv]
  cases find : collect g.stock g.result with
  | none => simp
  | some pair =>
    obtain ⟨vs,t⟩ := pair
    have eq := fun (b : Bool) (e : Issue) (v : Option Issue) =>
      show (if b then some e else v) = none ↔ b = false ∧ v = none by cases b <;> simp
    by_cases nd : ((required z).map Ref.slot).Nodup
    · simp only [nd,not_true_eq_false,ite_false,eq]
      cases pure : c.pureFn <;> cases d : due g.stock vs <;>
        simp [d,fitsReturn,List.all_eq_true,pure] <;> grind
    · simp [nd]

def inspectPath (c : Context) (p : Path) : Option Issue :=
  match check c {} (order p) with
  | .error e => some e
  | .ok g => match normal p with
    | none => none
    | some (site,z) => finish c g site z

-- A deferred replacement of a named result requires backed slots.
-- A write through an existing reference is a different effect.
def early : Path → Option Site
  | .later op p => match op.effect with
    | .assign _ => some op.site
    | _ => early p
  | .now _ p => early p
  | _ => none

def snapshots (c : Context) (p : Path) : Bool :=
  (c.pureFn && promotes c.contract) || (early p).isNone

def diagnose (c : Context) (p : Path) : Option Issue :=
  match inspectPath c p with
  | some e => some e
  | none =>
    if !snapshots c p then some ⟨(early p).getD ⟨0,0,0⟩,(early p).getD ⟨0,0,0⟩,.invalid⟩
    else if effects p && prefixOK c p then none else
    let site := ((order p).head?.map Op.site).getD ((normal p).map Prod.fst |>.getD ⟨0,0,0⟩)
    some ⟨site,site,.contract⟩

def Legal (c : Context) (p : Path) : Prop :=
  effects p ∧ prefixOK c p ∧ snapshots c p ∧ ∃ g, check c {} (order p) = .ok g ∧ ∀ s z, normal p = some (s,z) → Closed c g z

theorem empty : Good {} := by simp [Good,State.ids]

theorem diagnostics (c p) : diagnose c p = none ↔ Legal c p := by
  have result : diagnose c p = none ↔ effects p ∧ prefixOK c p ∧ snapshots c p ∧ inspectPath c p = none := by
    cases h : inspectPath c p <;> cases hs : snapshots c p <;> simp [diagnose,h,hs]
  rw [result]
  unfold inspectPath Legal
  cases found : check c {} (order p) with
  | error => simp
  | ok g =>
    have inv := (actions empty found).1
    cases endAt : normal p with
    | none => simp
    | some v => obtain ⟨s,z⟩ := v; simp [closure inv]

theorem lowering {c p} (ok : Legal c p) :
    ∃ g, run {} (schedule p []) = some g ∧ Good g.stock ∧
    (∀ op ∈ order p, ∀ u, op.effect = .access u → Lawful c.pureFn (fields true c.shape) c.heap u) ∧
    (∀ op ∈ order p, op.effect = .external → c.pureFn = false) ∧
    ∀ s z, normal p = some (s,z) → Closed c g z := by
  obtain ⟨_,_,_,g,ready,post⟩ := ok
  obtain ⟨inv,done,legal,external⟩ := actions empty ready
  exact ⟨g,by simpa [lifo] using done,inv,legal,external,post⟩

theorem promoted {c p s z} (ok : Legal c p) (pure : c.pureFn)
    (endAt : normal p = some (s,z)) (first) :
    ∃ g vs t, run {} (schedule p []) = some g ∧ Realizes g.stock g.result vs t ∧
    route true g.stock.issued [] vs (required z) ∧
    let dst := ThorStorage.promote (mask vs first) t first
    let bill := receipt g.stock vs t
    ThorStorage.flatten dst = t ∧ marks dst = flags [] vs ∧ (ThorStorage.roots dst).Nodup ∧
    (ThorStorage.roots dst).length = (required z).length ∧
    ∀ i ∈ ThorContracts.reclaim bill, i ∉ bill.named ∧ i ∉ bill.ids := by
  obtain ⟨g,ran,_,_,_,post⟩ := lowering ok
  obtain ⟨vs,t,shape,_,plan,_,done,_⟩ := post s z endAt
  rw [pure] at plan
  obtain ⟨values,ids⟩ := ThorStorage.rebuild (mask vs first) t first
  have size := (payload shape).1
  have routed := (planned plan).1
  exact ⟨g,vs,t,ran,shape,plan,values,occurrences shape first,ThorStorage.distinct ..,
    by simp [ids,← size,routed],anonymous (done pure) t⟩

end ThorPermitFlow
