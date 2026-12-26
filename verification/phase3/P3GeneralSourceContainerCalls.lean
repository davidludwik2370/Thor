import P3GeneralSourceContainer
import P3GeneralRowProgram

/- The caller and helper have disjoint lexical slots. Look up the
   callee from the caller's file and keep capacity by actual binder.
   This is a check of ownership effects, independent of the allocator's
   choice when a dynamic list needs more backing storage. -/
namespace Production.Standard.General.Source.Raw.Check.Container
open PartC (Site)
open Sequence.Fold Contracts.Rows Reference.Surface.Ownership
set_option autoImplicit false

-- Each fixed-capacity list has inline storage. A dynamic list with
-- identical current capacity is still allowed to grow.
def inlineCount : Ground → Option Nat
  | .aggregate "fixed-capacity" [("len",.native "int"),("storage",.fixed n _)] => some n
  | _ => none

abbrev Limits := List (Site × Nat)

structure Places where
  params : Limits
  fixed : Limits
  locked : List Site

def places (s : Universe) (a : Catalog.Answers) (d : Decl) (params : Limits) :
    Option Places := do
  let (_,body) ← d.routine
  let decls := fold (fun t parts => (if variableGroup t then [t] else []) ++ parts.flatMap Prod.snd) body
  let mut fixed := []
  let mut locked := []
  for t in decls do
    let [x] ← localNames d.unit t | none
    if (details t).edits.any (·.2.2 == "=") then locked := x.site :: locked
    if let some ty := child t "type" then
      let v ← Slot.localType s a d.unit [] (constants s a a) (Types.definitions s a) ty
      if let some n := inlineCount v then
        guard (v == bounded n (.slice (.native "int")))
        fixed := (x.site,n) :: fixed
  return ⟨params,fixed,locked⟩

def statement (ps : Places) : Batch.ReadStatement := fun scope terms => do
  if let [x,colon,op,fn,args] := terms then
    if colon.text == ":" then
      if ps.locked.contains x.site && op.text == ">" && fn.text == "make" then
        let (.slice,n) ← Caller.make args | none
        return (.new (Calls.span fn.site args.site) x.site .slice n,← scope.declare x .slice)
      if let some _ := ps.fixed.lookup x.site then
        guard (op.text == "[" && fn.text == "[" && args.text == "int")
        return (.new (← Calls.region terms) x.site .list 0,← scope.declare x .list)
  Caller.statement scope terms

def parameters (h : Linking.Head Ground) : Option Limits := do
  let mut caps := []
  for f in h.inputs do
    match f.param.type with
    | .native "bool" | .slice (.native "int") | .slice (.slice (.native "int"))
    | .pointer false (.slice (.native "int")) | .pointer false (.dynamic (.slice (.native "int"))) =>
       pure ()
    | .pointer false ty =>
      let n ← inlineCount ty
      guard (ty == bounded n (.slice (.native "int")))
      caps := (f.binder,n) :: caps
    | _ => return ← none
  return caps

def helper (s : Universe) (a : Catalog.Answers) (caller key : Site) :
    Option ((String × Procedure) × Limits) := do
  let d ← declared s a key
  let name := d.binder.entry.name
  let e ← resolve s a ⟨caller,name,none,[]⟩
  guard (e.site == key && !reserved.contains name)
  let proc ← project s a key
  let h ← Types.signature s a key
  let caps ← parameters h
  return ((name,proc),caps)

structure Plan where
  helpers : Caller.Helpers
  places : Places
  body : List Batch.Instruction
  depth : Nat

def program (s : Universe) (a : Catalog.Answers) (dir : String) : Option Plan := do
  let (main,_) ← executable s a dir
  let d ← declared s a main
  guard (freeNames s a (← Types.signature s a main))
  guard (← annotations d).contract.isEmpty
  let keys ← active s a
  -- Other declarations can coexist with this judgment. An unsupported
  -- call still fails lookup in the projected helper table. The whole
  -- program continues to owe an independent check of every declaration.
  let pairs := (keys.filter (· != main)).filterMap (helper s a main)
  let hs := pairs.map Prod.fst
  guard (!hs.isEmpty && (hs.map Prod.fst).Nodup)
  let ps ← places s a d (pairs.flatMap Prod.snd)
  let code ← Batch.programWith (statement ps) (weight d) ⟨hs,[],false⟩ (lines (← block d))
  return ⟨hs,ps,code,weight d⟩

-- A checked path can send at most one row per destination. Inline
-- lists accept it exactly when the original local has spare capacity.
-- Repeated failed attempts are possible only at capacity.
def fits (ps : Places) (f : Caller.Frame) (c : Caller.Call) (p : Path) : Bool :=
  p.log.all fun action =>
    match action.event with
    | .append dest success =>
      match ps.params.lookup dest with
      | none => true
      | some n => ((c.inputs.lookup dest).bind fun u => f.vars.lookup u.key).any fun cell =>
        match cell with
        | .list size cap => cap == n && size ≤ n && success == decide (size < n)
        | _ => false
    | _ => true

-- Closing the outer table must not hide the earlier drain from an
-- alias. The frame retains the old status of the same lexical slot.
def closedAfterDrain (s : Caller.Frame) (u : Caller.Use) : Contracts.Check Unit := do
  let key := match s.vars.lookup u.key with
    | some (.aliasRow k) => k
    | _ => u.key
  if s.vars.lookup key == some .closed then
    if let some p := s.vars.findSome? (fun (k,v) =>
        if k == key then match v with | .drained pos => some pos | _ => none else none) then
      return ← Contracts.reject u.site [p] "contract-drain"

def permitted (ps : Places) (s : Caller.Frame) (a : Caller.Call) :
    Contracts.Check Unit := do
  for f in a.formals do
    let u ← Contracts.obtain? (a.inputs.lookup f.binder)
    closedAfterDrain s u
    if f.shape == .list then
      Contracts.require (ps.params.lookup f.binder == ps.fixed.lookup u.key)
    if f.shape == .emptySlot then
      if let .owner _ ← s.fetch u then return ← Contracts.reject u.site [a.atCall] "contract-owns"

def prepare (ps : Places) (s : Caller.Frame) (a : Caller.Call) :
    Contracts.Check Caller.Call :=
  match permitted ps s a with
  | .error e => .error e
  | .ok _ => .ok {a with paths := a.paths.filter (fits ps s a)}

def select (ps : Places) : Batch.Select := fun s x => do
  match x with
  | .flag _ => Caller.select s x
  | .call a => Caller.call s (← prepare ps s a)

def step (ps : Places) : Batch.Act := fun s cmd => do
  match cmd with
  | .new _ k .list _ =>
    if let some cap := ps.fixed.lookup k then return [s.put k (.list 0 cap)]
  | .free _ u _ =>
    closedAfterDrain s u
    Contracts.require ((ps.fixed.lookup u.key).isNone)
  | .store p k .. =>
    closedAfterDrain s ⟨k,p⟩
    Contracts.require (!ps.locked.contains k)
  | .index p _ k _ => closedAfterDrain s ⟨k,p⟩
  | .print p k _ => closedAfterDrain s ⟨k,p⟩
  | .each _ u | .releaseItem u _ => closedAfterDrain s u
  | .call c => return (← Caller.call s (← prepare ps s c)).map Prod.snd
  | .save key neg test =>
    return (← select ps s test).map fun (b,t) => {t with flags := (key,b != neg)::t.flags}
  | _ => pure ()
  Batch.action s cmd

def inspect (p : Plan) : Contracts.Check (List Caller.Frame) := do
  Batch.review p.helpers
  let states ← Batch.walkWith (step p.places) (select p.places) p.depth p.body {}
  Contracts.require (!states.isEmpty && states.all (·.pending.isEmpty))
  return states

-- Inline storage never has an outer allocation to free. Both kinds
-- of list owe cleanup for any rows still present. Keep this count
-- independent of whether a procedure satisfies its contract.
def outstanding (ps : Places) (f : Caller.Frame) :=
  (Batch.outstanding f).filter fun k =>
    match f.vars.lookup k with
    | some (.list 0 0) => false
    | some (.list 0 _) | some (.drained _) => (ps.fixed.lookup k).isNone
    | _ => true

def bodyFault (s : Universe) (a : Catalog.Answers) (k : Site) : Option Cause := do
  let p ← project s a k
  (← Contracts.Rows.audit p).head?

def fault (s : Universe) (a : Catalog.Answers) (i : Origins.Prepared) : Option Cause := do
  if let some e := (← active s a).findSome? (bodyFault s a) then return e
  guard (Requests.executable i.command)
  let p ← program s a (← i.entries.head?).dir
  let .error (some cause) := inspect p | none
  return cause

-- Resolve a missing effect check only in the negative direction.
-- The source execution still needs the ordinary representation rules.
def diagnose (s : Universe) (a : Catalog.Answers) (i : Origins.Prepared) : Preflight → Preflight
  | .incomplete =>
    match fault s a i with
    | some e => .invalid e []
    | none => .incomplete
  | v => v

theorem noAdmission {s a i v} : diagnose s a i v = .ready ↔ v = .ready := by
  cases v <;> simp only [diagnose]
  all_goals first | exact Iff.rfl | split <;> simp

end Production.Standard.General.Source.Raw.Check.Container
