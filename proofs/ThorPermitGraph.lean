import ThorPermitSession

/- Specialization graph. The effect table is keyed by the contract
   identity in the resolved ABI, shared by calls and procedure bodies.
   Forward edges, mutual recursion and sets of callback targets use the
   same lookup. Empty unknown target sets cannot stand in for nil. -/
namespace ThorPermitGraph
open ThorPermitAccess (Shapes)
open ThorPermitContract (Interface Env)
open ThorPermitFlow (Context Path Issue diagnose signature promotes Legal)
open ThorElabProgram (Instance registry)
open ThorElabSpecialize (Spec Registry)
open ThorTyped (Site)
open ThorInvokePlan (Profile)
set_option maxHeartbeats 2500000

abbrev Catalog := Nat → Option Interface

structure Branch where
  heap : ThorRegions.Heap
  env : Env
  path : Path

structure Edge where
  site : Site
  profile : Profile
  targets : List Spec
  nilOnly : Bool := false

structure Node where
  site : Site
  code : Instance
  exits : List Branch
  calls : List Edge := []
  depth : Nat := 0

def context (sh : Shapes) (d : Node) (a : Interface) (b : Branch) : Context :=
  ⟨d.code.spec.abi.pureFn,sh,b.heap,b.env,a⟩

def instances (ns : List Node) := ns.map Node.code

def connect (r : Registry) (pureFn : Bool) (e : Edge) :=
  (e.nilOnly == e.targets.isEmpty) &&
  (!pureFn || e.profile.pureFn) &&
  e.targets.all (fun s => decide (s ∈ r ∧ s.abi = e.profile))

def first (f : α → Option Issue) : List α → Option Issue
  | [] => none
  | x::xs => match f x with
    | none => first f xs
    | some err => some err

theorem every (f : α → Option Issue) (xs : List α) :
    first f xs = none ↔ ∀ x ∈ xs, f x = none := by
  induction xs with
  | nil => simp [first]
  | cons x xs ih => cases h : f x <;> simp [first,h,ih]

-- Expand inline storage according to the same specialized field table
-- as 8.7. A depth witness is supplied for inline aggregates. No guess
-- that an unresolved field or a cycle has zero obligations.
def slots (native : Bool) (sh : Shapes) : Nat → ThorFrontInfer.Ty → Option Nat
  | fuel,t =>
    match ThorFrontInfer.underlying t with
    | .wrap "[]" _ | .wrap "[dynamic]" _ | .atom "string" _ | .mapOf .. => some 1
    | .wrap k elem =>
      if let some n := ThorLocalTyping.arrayLength k then
        match fuel with
        | 0 => none
        | n'+1 => (slots native sh n' elem).map (n * ·)
      else if k == "^" || k == "[^]" then some 0 else none
    | owner@(.record ..) => match fuel with
      | 0 => none
      | n+1 => do
        let s ← sh owner
        let fs := if native then (ThorElabFields.compile s).2 else ThorElabFields.schema s
        let counts ← (fs.filter (fun x => x.field.name != "_")).mapM fun x =>
          slots native sh n x.field.ty
        return counts.sum
    | .atom .. | .arg "proc" .. | .arg "fn" .. => some 0
    | _ => none

theorem slotsSame (sh depth) : slots true sh depth = slots false sh depth := by
  induction depth with
  | zero => funext t; rw [slots,slots]
  | succ n ih =>
    funext t
    rw [slots,slots]
    simp only [ih,ThorElabFields.derived]
    rfl

def fits (native : Bool) (sh : Shapes) (d : Node) (a : Interface) :=
  let p := d.code.spec.abi
  let count := slots native sh d.depth
  let inputs := p.args.mapM count
  let outputs := p.results.mapM count
  let status := p.results.filter fun t => ThorFrontInfer.underlying t == ThorLocalTyping.boolean
  signature p.pureFn a &&
    (!a.hasStatus || status.length == 1) &&
    inputs.any (fun ns => decide (ns.sum ≤ a.inputs.length) &&
      (!p.args.isEmpty || a.inputs.isEmpty)) &&
    (outputs.map List.sum == some a.outputs.length)

theorem interfaceSame (sh d a) : fits true sh d a = fits false sh d a := by
  simp only [fits,slotsSame]

def examine (db : Catalog) (sh : Shapes) (r : Registry) (d : Node) : Option Issue :=
  let p := d.code.spec.abi
  let fail := some (ThorPermitAccess.Error.mk d.site d.site .contract)
  match db p.contract with
  | none => fail
  | some a =>
    if !(fits true sh d a && (d.code.ownsResult == promotes a) && !d.exits.isEmpty)
    then fail
    else match first (fun b => diagnose (context sh d a b) b.path) d.exits with
    | some why => some why
    | none => first (fun e => if connect r p.pureFn e then none
        else some ⟨e.site,d.site,.target⟩) d.calls

def check (db : Catalog) (sh : Shapes) (ns : List Node) :=
  first (examine db sh (registry (instances ns))) ns

structure Valid (db : Catalog) (sh : Shapes) (ns : List Node) : Prop where
  node : ∀ d ∈ ns, ∃ a, db d.code.spec.abi.contract = some a ∧
    fits false sh d a ∧ d.code.ownsResult = promotes a ∧
    d.exits ≠ [] ∧
    (∀ b ∈ d.exits, Legal (context sh d a b) b.path) ∧
    ∀ e ∈ d.calls, connect (registry (instances ns)) d.code.spec.abi.pureFn e

theorem decision (db sh ns) : check db sh ns = none ↔ Valid db sh ns := by
  have localRule (d : Node) : examine db sh (registry (instances ns)) d = none ↔
      ∃ a, db d.code.spec.abi.contract = some a ∧
      fits false sh d a ∧ d.code.ownsResult = promotes a ∧
      d.exits ≠ [] ∧ (∀ b ∈ d.exits, Legal (context sh d a b) b.path) ∧
      ∀ e ∈ d.calls, connect (registry (instances ns)) d.code.spec.abi.pureFn e := by
    cases contract : db d.code.spec.abi.contract with
    | none => simp [examine,contract]
    | some a =>
      have paths := every (fun b => diagnose (context sh d a b) b.path) d.exits
      cases found : first (fun b => diagnose (context sh d a b) b.path) d.exits <;>
        simp [examine,contract,found,interfaceSame,← ThorPermitFlow.diagnostics,← paths]
      · split <;> simp [every] <;> grind
      · split <;> simp
  rw [check,every]
  exact ⟨fun h => ⟨fun d m => (localRule d).mp (h d m)⟩,
    fun h d m => (localRule d).mpr (h.node d m)⟩

theorem target {db sh ns} (ok : Valid db sh ns) {d e s}
    (mem : d ∈ ns) (link : e ∈ d.calls) (possible : s ∈ e.targets) :
    ∃ dest ∈ ns, dest.code.spec = s ∧ s.abi = e.profile ∧
      (d.code.spec.abi.pureFn → s.abi.pureFn) := by
  obtain ⟨_,_,_,_,_,_,calls⟩ := ok.node _ mem
  have h := calls _ link
  simp only [connect,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  obtain ⟨registered,eq⟩ := h.2 _ possible
  obtain ⟨inst,hi,rfl⟩ := List.mem_map.mp registered
  obtain ⟨dest,hd,rfl⟩ := List.mem_map.mp hi
  exact ⟨dest,hd,rfl,eq,fun pure => by simpa [pure,eq] using h.1.2⟩

inductive Reach (ns : List Node) (start : Node) : Node → Prop where
  | here : start ∈ ns → Reach ns start start
  | more : Reach ns start d → e ∈ d.calls → dest ∈ ns → dest.code.spec ∈ e.targets →
      Reach ns start dest

theorem purity {db sh ns start dest} (ok : Valid db sh ns) (fromFn : start.code.spec.abi.pureFn)
    (path : Reach ns start dest) : dest ∈ ns ∧ dest.code.spec.abi.pureFn := by
  induction path with
  | here m => exact ⟨m,fromFn⟩
  | more _ e m possible ih =>
    obtain ⟨_,_,_,_,pure⟩ := target ok ih.1 e possible
    exact ⟨m,pure ih.2⟩

theorem purePath {db sh ns start dest} (ok : Valid db sh ns) (fromFn : start.code.spec.abi.pureFn)
    (path : Reach ns start dest) {b} (mem : b ∈ dest.exits) :
    (∀ op ∈ ThorPermitFlow.order b.path, op.effect ≠ .external) ∧
    ∀ op ∈ ThorPermitFlow.order b.path, ∀ u, op.effect = .access u →
      u.source = .local ∨ (u.source = .input ∧ ∀ v t,
        ThorLocalAccess.Located (ThorPermitAccess.fields true sh) u.cell.ty u.parts v t →
        ThorLocalAccess.demand t u.kind = none) := by
  obtain ⟨inside,pure⟩ := purity ok fromFn path
  obtain ⟨_,_,_,_,_,paths,_⟩ := ok.node _ inside
  obtain ⟨_,_,_,use,ext,_⟩ := ThorPermitFlow.lowering (paths b mem)
  constructor
  · intro op m e
    exact Bool.noConfusion (pure.symm.trans (ext op m e))
  intro op m u e
  obtain ⟨v,t,loc,_,mode,_⟩ := use op m u e
  rcases mode pure with yes | ⟨input,read⟩
  · exact Or.inl yes
  refine Or.inr ⟨input,?_⟩
  intro w ty other
  have eq := Option.some.inj ((ThorLocalAccess.location.mpr loc).symm.trans
    (ThorLocalAccess.location.mpr other))
  cases eq
  simpa using read

theorem effects {db sh ns} (ok : Valid db sh ns) {d b s z}
    (mem : d ∈ ns) (branch : b ∈ d.exits) (exit : ThorPermitFlow.normal b.path = some (s,z)) :
    ∃ a, db d.code.spec.abi.contract = some a ∧
      ThorPermitSession.Returns (context sh d a b) b.path z ∧
      ∀ x ∈ z.args, ThorPermitFlow.projection x.formal
        ((ThorPermitFlow.schedule b.path []).filterMap ThorPermitFlow.effect) =
          ThorPermitFlow.expected x := by
  obtain ⟨a,decl,_,_,_,paths,_⟩ := ok.node _ mem
  have equal (p : Path) (h : ThorPermitFlow.normal p = some (s,z)) :
      ThorPermitFlow.lines p = z.args := by
    induction p with
    | now _ p ih | later _ p ih => exact ih h
    | stop => contradiction
    | leave => cases h; rfl
  have projection := (ThorPermitFlow.agreement (paths b branch).1).2
  rw [equal b.path exit] at projection
  exact ⟨a,decl,⟨paths b branch,s,exit⟩,projection⟩

end ThorPermitGraph
