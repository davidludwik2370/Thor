import P3RowSyntax

/- Compute observable ownership actions directly from the function body.
   An unsuccessful append is observable in control flow. A Boolean input
   is chosen at most once, even across distinct tests or copied values. -/
namespace Production.Standard.Contracts.Rows
open PartC
set_option autoImplicit false

inductive Event where
  | put (dst : Site)
  | append (dst : Site) (inserted : Bool)
  | rows
  | outer
  deriving DecidableEq

structure Action where
  site : Site
  root : Site
  event : Event
  deriving DecidableEq

structure Path where
  flags : List (Site × Bool) := []
  log : List Action := []
  cleanup : List Action := []
  branches : List (Site × Bool) := []
  finished : Bool := false
  value : Option Bool := none
  deriving DecidableEq

def Path.emit (s : Path) (p x : Site) (op : Event) : Path :=
  {s with log := s.log ++ [⟨p,x,op⟩]}

def Path.actions (s : Path) (x : Site) :=
  (s.log.filter (·.root == x)).map Action.event

def eval : Test → Path → List (Bool × Path)
  | .literal b,s => [(b,s)]
  | .localFlag binder,s =>
    match s.flags.lookup binder with
    | some b => [(b,s)]
    | none => [false,true].map fun b => (b,{s with flags := (binder,b)::s.flags})
  | .neg x,s => (eval x s).map (fun (b,t) => (!b,t))
  | .short skip x y,s => (eval x s).flatMap fun (b,t) =>
    if skip == b then [(b,t)] else eval y t
  | .appended p dst input expect,s =>
    [false,true].map fun b => (b == expect,s.emit p input (.append dst b))

def Path.exitBlock (s : Path) (outer : List Action) :=
  {s with log := s.log ++ s.cleanup, cleanup := outer}

-- Enter each block with its own defer list. Capture a return value
-- first, run each exited scope's pending actions in LIFO order, and
-- suppress all subsequent statements on this path.
def walk : Nat → List Command → Path → Option (List Path)
  | 0,_,_ => none
  | n+1,code,parent => do
    let states ← code.foldlM (fun states cmd => do
      let next ← states.mapM fun (s : Path) => do
        if s.finished then return [s]
        match cmd with
        | .write site dst src => return [s.emit site src (.put dst)]
        | .each _ site src => return [s.emit site src .rows]
        | .release site input later =>
          if later then return [{s with cleanup := ⟨site,input,.outer⟩::s.cleanup}]
          return [s.emit site input .outer]
        | .save slot x => return (eval x s).map fun (b,t) => {t with flags := (slot,b)::t.flags}
        | .branch site x yes no =>
          let arms ← (eval x s).mapM fun (flag,t) =>
            walk n (if flag then yes else no) {t with branches := (site,flag)::t.branches}
          return arms.flatten
        | .leave _ none => return [{s with finished := true}]
        | .leave _ (some x) =>
          return (eval x s).map fun (b,t) => {t with value := some b, finished := true}
      return next.flatten) [{parent with cleanup := []}]
    return states.map (·.exitBlock parent.cleanup)

def exits (p : Procedure) : Option (List Path) := do
  let paths ← walk p.weight p.code {}
  guard (!paths.isEmpty && paths.all (fun x =>
    x.cleanup.isEmpty && x.value.isSome == p.env.returning.isSome))
  return paths

-- All uses of this input must go to the nominated destination. A retry
-- may follow failure. No second attempt or other use may follow success.
def pushResult (target : Site) : List Event → Option Bool
  | [] => some false
  | .append dst b::rest => do
    guard (dst == target)
    if b then
      guard rest.isEmpty
      return true
    pushResult target rest
  | _ => none

def moved (dst : Component) (events : List Event) : Option Bool :=
  match dst.shape with
  | .list => pushResult dst.binder events
  | .emptySlot =>
    if events.isEmpty then some false else
    if events == [.put dst.binder] then some true else none
  | _ => none

def outcome (s : Path) := s.value.getD false

def correct (d : Demand) (s : Path) : Bool :=
  let ops := s.actions d.input.binder
  let active := d.active (outcome s)
  match d.clause.kind,d.destination with
  | .take,some target => moved target ops == some active
  | .drain,none => d.input.shape == .rows && ops == [.rows]
  | .consume,none => d.input.shape == .rows &&
    ops == (if active then [.rows,.outer] else [])
  | _,_ => false

-- Source locations for the first disagreement between paths with
-- the same Boolean result. Absence of a matching source branch does
-- not waive the obligation on that result.
def conflict (d : Demand) (paths : List Path) :=
  paths.findSome? fun a => paths.findSome? fun b => do
    guard (a.value == b.value && correct d a != correct d b)
    let (site,_) ← a.branches.find? fun (p,x) => b.branches.contains (p,!x)
    return site

def difference (p : Procedure) (paths : List Path) (d : Demand) : Cause :=
  if let some site := conflict d paths then ⟨"check","contract-guard",site,[]⟩
  else if d.destination.isSome || d.clause.test.isSome then
    ⟨"check",if d.destination.isSome then "contract-owns" else "contract-guard",p.atContract,[]⟩
  else ⟨"check",label d.clause.kind,d.clause.atClause,[d.input.binder]⟩

def errors (p : Procedure) (paths : List Path) :=
  (p.obligations.filter (fun d => !paths.all (correct d))).map (difference p paths)

def audit (p : Procedure) : Option (List Cause) := do
  return errors p (← exits p)

theorem eachExit {p paths} (ok : audit p = some []) (ran : exits p = some paths)
    {d s} (contract : d ∈ p.obligations) (possible : s ∈ paths) : correct d s := by
  have all : errors p paths = [] := by simpa [audit,ran] using ok
  have yes : paths.all (correct d) := by
    by_cases h : paths.all (correct d)
    · exact h
    · have present : difference p paths d ∈ errors p paths :=
        List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨contract,by simp [h]⟩,rfl⟩
      simp [all] at present
  exact List.all_eq_true.mp yes s possible

theorem skipped {test x s skip} (only : eval test s = [(skip,x)]) (other : Test) :
    eval (.short skip test other) s = [(skip,x)] := by simp [eval,only]

theorem insertedOnce {p dst src b expect s}
    (hit : (b,s) ∈ eval (.appended p dst src expect) {}) :
    s.log = [⟨p,src,.append dst (b == expect)⟩] := by
  cases expect <;> cases b <;> simp [eval,Path.emit] at hit <;> subst s <;> rfl

end Production.Standard.Contracts.Rows
