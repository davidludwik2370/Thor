import ThorSemanticArithmetic
import ThorParsedPure

/- Static ownership projection for named flat slices. Expand both arms,
   including early exits. A block has a private defer stack. A return
   snapshots its value before draining every outstanding stack. -/
namespace ThorSemanticEffects
open ThorSemanticSites
open ThorFrontResolve (edge ids)
open ThorPermitFlow (Op Path Context Issue Legal diagnose)
open ThorPermitOwners (Handle)
open ThorRegions (Ref)
open ThorTyped (Site)

def decimal (f : File) (n : Nat) : Option Nat := do
  guard (kind f n == "Literal" && op f n == "integer")
  (String.ofList ((bytesAt f n).map Char.ofNat)).toNat?

def bound (f : File) (n : Nat) (key : String) (fallback : Nat) :=
  match edge f.l n key with
  | none => some fallback
  | some x => decimal f x

def sliceType (f : File) (n : Nat) : Bool :=
  kind f n == "ArrayType" && (bytesAt f n).take 2 == [91,93] &&
    (edge f.l n "elem").any (fun i => builtin f i "int")

def allocation (f : File) (slot x : Nat) : Option Ref := do
  guard (kind f x == "Call" && builtin f (← edge f.l x "callee") "make")
  let [ty,n] ← group f x "args" | none
  guard (sliceType f ty)
  let len ← decimal f n
  -- This is a finite witness for the owner machine, not storage at run time.
  guard (len ≤ f.bytes.length)
  return ⟨slot,0,.scalar 0,0,len,true⟩

def refOf : Handle → Ref
  | .ticket r | .borrow r => r

def window (h : Handle) (lo hi : Nat) : Option Handle := do
  let r := refOf h
  guard (lo ≤ hi && hi ≤ r.size)
  return .borrow {r with base := r.base + lo,size := hi - lo}

theorem within {h lo hi v} (ok : window h lo hi = some v) :
    v = .borrow (refOf v) ∧ ThorContracts.contained (refOf h) (refOf v) = true ∧
    (refOf v).base = (refOf h).base + lo ∧ (refOf v).size = hi - lo := by
  simp [window,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨_,_⟩,rfl⟩ := ok
  cases h <;> simp [ThorContracts.contained,refOf] at *
  all_goals omega

-- Follow each alias through its own resolved initializer. The slot of
-- the allocation, not the alias name, is the key used at a later read.
def handle (f : File) : Nat → Nat → Option Handle
  | 0,_ => none
  | fuel+1,x => do
    if kind f x == "Slice" then
      let v ← handle f fuel (← edge f.l x "expr")
      return ← window v (← bound f x "low" 0) (← bound f x "high" (refOf v).size)
    guard (kind f x == "Ident")
    let (decl,slot) ← target f x
    guard (kind f decl == "Declaration" && ids f.l decl == [slot])
    let [rhs] ← group f decl "values" | none
    if kind f rhs == "Call" then return .ticket (← allocation f slot rhs)
    handle f fuel rhs

def resolved (f : File) := handle f (f.w.length+1)

def release (f : File) (stmt : Nat) : Option Op := do
  guard (kind f stmt == "ExpressionStatement")
  let call ← edge f.l stmt "expr"
  guard (kind f call == "Call" && builtin f (← edge f.l call "callee") "delete")
  let [arg] ← group f call "args" | none
  return ⟨site f call,.localOp (.drop (← resolved f arg))⟩

def access (f : File) (n : Nat) (write : Bool) : Option Op := do
  guard (kind f n == "Index")
  let v := refOf (← resolved f (← edge f.l n "expr"))
  let i ← decimal f (← edge f.l n "index")
  guard (i < v.size)
  return ⟨site f n,.localOp (.use {v with base := v.base + i,size := 1} write)⟩

def before (ops : List Op) (p : Path) := ops.foldr Path.now p

theorem stack (ops : List Op) (p : Path) :
    ThorPermitFlow.order (before ops p) = ops ++ ThorPermitFlow.order p ∧
    ThorPermitFlow.normal (before ops p) = ThorPermitFlow.normal p := by
  induction ops with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih => simp [before,List.foldr_cons,ThorPermitFlow.order,ThorPermitFlow.normal] at ih ⊢; exact ih

inductive Code where
  | seq (xs : List Code)
  | branch (a b : Code)
  | now (op : Op)
  | later (op : Op)
  | acquire (op : Op) (cleanup : Option Op)
  | result (site : Site) (read : Option Op) (v : Option Handle)
  | status (site : Site) (value : Bool)
  | stop

def returned (s : Site) (v : Option Handle) (stack : List Op) :=
  match v with
  | none => before stack (.leave s ⟨false,[],[]⟩)
  | some h => Path.now ⟨s,.assign (.node h .scalar .scalar)⟩
      (before stack (.leave s ⟨false,[],[⟨.owned,refOf h⟩]⟩))

-- Fallthrough is a distinct outcome. A missing or unsupported return
-- must not be accepted as an empty path set.
abbrev Plans := List (Option Path)
def prefixOps (ops : List Op) (ps : Plans) := ps.map (Option.map (before ops))

def paths : Nat → List Code → List Op → List Op → Plans → Option Plans
  | 0,_,_,_,_ => none
  | _+1,[],localOps,_,next => some (prefixOps localOps next)
  | n+1,c::cs,localOps,outer,next => do
    let rest := fun st => paths n cs st outer next
    match c with
    | .now op => return prefixOps [op] (← rest localOps)
    | .later op => rest (op :: localOps)
    | .acquire op drop => return prefixOps [op] (← rest (drop.toList ++ localOps))
    | .result s read v => return prefixOps read.toList [some (returned s v (localOps ++ outer))]
    | .status s b => return [some (before (localOps ++ outer) (.leave s ⟨b,[],[]⟩))]
    | .stop => return [some (.stop [])]
    | .seq xs => paths n xs [] (localOps ++ outer) (← rest localOps)
    | .branch a b =>
      let tail ← rest localOps
      let arm := fun x => paths n [x] [] (localOps ++ outer) tail
      return (← arm a) ++ (← arm b)

theorem alternatives {n a b cs xs ys cont ps}
    (ok : paths (n+1) (.branch a b::cs) xs ys cont = some ps) :
    ∃ tail left right, paths n cs xs ys cont = some tail ∧
      paths n [a] [] (xs ++ ys) tail = some left ∧
      paths n [b] [] (xs ++ ys) tail = some right ∧ ps = left ++ right := by
  simp [paths,Option.bind_eq_some_iff] at ok
  obtain ⟨t,h,u,i,v,j,rfl⟩ := ok
  exact ⟨t,u,v,h,i,j,rfl⟩

theorem early (n cs xs ys cont s) :
    paths (n+1) (.result s none none::cs) xs ys cont =
      some [some (before (xs ++ ys) (.leave s ⟨false,[],[]⟩))] := rfl

theorem deferred (n op cs xs ys cont) :
    paths (n+1) (.later op::cs) xs ys cont = paths n cs (op::xs) ys cont := rfl

def parse (f : File) (owned : Bool) : Nat → Nat → Option Code
  | 0,_ => none
  | n+1,i => do
    let sub := parse f owned n
    match kind f i with
    | "Block" => return .seq (← (children f i).mapM sub)
    | "Declaration" =>
      let [x] := ids f.l i | none
      let [rhs] ← group f i "values" | none
      guard (name f x != "_" && (edge f.l i "type").isNone)
      if kind f rhs == "Call" then
        let v ← allocation f x rhs
        let acquire : Op := ⟨site f x,.localOp (.acquire v.slot v.kind (List.replicate v.size 0) (site f x))⟩
        let drop : Op := ⟨site f x,.localOp (.drop (.ticket v))⟩
        return .acquire acquire (if scopedOwner f x then some drop else none)
      guard (!scopedOwner f x)
      let v ← resolved f rhs
      return .now ⟨site f rhs,.localOp (.use (refOf v) false)⟩
    | "If" =>
      let cond ← edge f.l i "cond"
      guard ((edge f.l i "init").isNone && kind f cond == "Ident" &&
        (target f cond).any fun t => kind f t.1 == "Field")
      let a ← sub (← edge f.l i "body")
      let b ← match edge f.l i "else" with
        | none => some (.seq [])
        | some j => sub j
      return .branch a b
    | "ExpressionStatement" =>
      let x ← edge f.l i "expr"
      if kind f x == "Call" && builtin f (← edge f.l x "callee") "panic" then
        let [arg] ← group f x "args" | none
        guard (kind f arg == "Literal")
        return .stop
      return .now (← release f i)
    | "Defer" => return .later (← release f (← edge f.l i "stmt"))
    | "Return" =>
      let [x] ← group f i "values" | none
      if owned then return .result (site f i) none (some (← resolved f x))
      if kind f x == "Literal" then return .result (site f i) none none
      return .result (site f i) (some (← access f x false)) none
    | _ => none

def context (owned : Bool) : Context :=
  ⟨true,fun _ => none,fun _ => ⟨0,.bytes,0,0,false,false⟩,{},
    ⟨[],[],if owned then [.owned] else [],false⟩⟩

def bodyCode (f : File) (proc : Nat) (owned : Bool) : Option Code := do
  if !owned then
    if let some p := ThorSemanticArithmetic.plan f proc then
      return .result (site f p.last) none none
    if let some atReturn := ThorParsedPure.resultAt f proc then
      return .result (site f atReturn) none none
  parse f owned (f.w.length+1) (← edge f.l proc "body")

def project (f : File) (proc : Nat) : Option (Context × List Path) := do
  guard (kind f proc == "Procedure" && (bytesAt f proc).take 2 == [102,110])
  let sig ← edge f.l proc "type"
  let rs ← edge f.l sig "results"
  let [field] := children f rs | none
  let ty ← edge f.l field "type"
  let owned := sliceType f ty
  guard (owned || builtin f ty "int")
  let code ← bodyCode f proc owned
  let ps ← paths (f.w.length+1) [code] [] [] [none]
  let plans ← ps.mapM id
  guard (!plans.isEmpty)
  return (context owned,plans)

def decidePaths (c : Context) := ThorPermitGraph.first (diagnose c)

theorem legal (c ps) : decidePaths c ps = none ↔ ∀ p ∈ ps, Legal c p := by
  simp only [decidePaths,ThorPermitGraph.every,ThorPermitFlow.diagnostics]

theorem allExits {f i c ps} (built : project f i = some (c,ps))
    (accepted : decidePaths c ps = none) :
    ps ≠ [] ∧ ∀ p ∈ ps, ∃ g, ThorPermitFlow.run {} (ThorPermitFlow.schedule p []) = some g ∧
      ThorPermitOwners.Good g.stock ∧ ∀ s z, ThorPermitFlow.normal p = some (s,z) →
        ThorPermitFlow.Closed c g z := by
  constructor
  · simp [project,guard,Option.bind_eq_some_iff] at built
    obtain ⟨_,_,_,_,_,h⟩ := built
    split at h <;> simp [Option.bind_eq_some_iff] at h
    grind
  · intro p member
    obtain ⟨g,h,good,_,_,closed⟩ := ThorPermitFlow.lowering ((legal c ps).mp accepted p member)
    exact ⟨g,h,good,closed⟩

end ThorSemanticEffects
