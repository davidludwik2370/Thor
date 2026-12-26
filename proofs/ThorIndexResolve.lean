import ThorIndexProduction

/- Resolve uses by declaration identity in a single fixed-input pass.
   Scope, field, name node, index *within* a field, annotation and the
   flattened parameter slot are distinct. No packet or expected site is
   used to resolve a use. -/
namespace ThorIndexResolve
open ThorInput ThorIndexSource ThorIndexRoute ThorIndexFrontend ThorIndexDispatch
open ThorIndexArena (Cached snapshot)
open ThorIndexBytes (Example raw)

structure Symbol where
  scope : Nat
  decl : Nat
  ident : Nat
  ordinal : Nat
  annotation : Nat
  name : Bytes
  ty : Ty
  deriving DecidableEq, Repr

abbrev Bind := Symbol × Nat
abbrev Table := List Bind
abbrev Query := Nat × Bytes

def lookup (table : Table) (q : Query) : Option Bind :=
  table.find? fun (s,_) => s.scope == q.1 && s.name == q.2

def search (table : Table) (name : Bytes) : List Nat → Option Bind
  | [] => none
  | owner::outer => (lookup table (owner,name)).orElse fun _ => search table name outer

theorem nearest {t x s b} (outer) (h : lookup t (s,x) = some b) :
    search t x (s::outer) = some b := by rw [search,h]; rfl

theorem visible {t x owners b} (h : search t x owners = some b) :
    b ∈ t ∧ b.1.scope ∈ owners ∧ b.1.name = x := by
  induction owners with
  | nil => contradiction
  | cons s rest ih =>
    rw [search] at h
    cases eq : lookup t (s,x) with
    | none =>
      rw [eq] at h
      obtain ⟨m,o,n⟩ := ih h
      exact ⟨m,List.mem_cons_of_mem _ o,n⟩
    | some v =>
      rw [eq] at h
      have same : v = b := Option.some.inj h
      subst v
      unfold lookup at eq
      have good := List.find?_some eq
      simp only [Bool.and_eq_true,beq_iff_eq] at good
      exact ⟨List.mem_of_find?_eq_some eq,by simp [good.1],good.2⟩

-- Replay positive and negative queries by use ID. History is generated
-- from this immutable source graph only. No carry-over between resolvers.
def memo (f : Nat → Option Bind) (past : List Nat) :=
  past.map fun i => (i,f i)

theorem stable (f : Nat → Option Bind) (past : List Nat) (useId : Nat) :
    ((memo f past).lookup useId).getD (f useId) = f useId := by
  induction past with
  | nil => rfl
  | cons i tail ih =>
    by_cases h : useId = i
    · subst i; simp [memo]
    · simpa [memo,List.lookup,show (useId == i) = false by simpa using h] using ih

def readName (src : Bytes) (w : Wire) (id : Nat) : Option Bytes := do
  let b := field src (← ident w id)
  guard (word (← w[id]?).name == b && identifier b)
  return b

def symbols (src : Bytes) (w : Wire) (ls : Links) (owner i : Nat) :
    Option (List Symbol) := do
  guard ((← w[i]?).kind == "Field")
  let ann ← role w ls i "type"
  let array := (← w[ann]?).kind == "ArrayType"
  let elem ← if array then do
      guard ((← ls[ann]?).roles.lookup "len" == none)
      role w ls ann "elem"
    else some ann
  guard (field src (← ident w elem) == word "int" && (← w[elem]?).name == "int")
  let names ← group w ls i "names"
  names.zipIdx.mapM fun (j,k) => do
    return ⟨owner,i,j,k,ann,← readName src w j,if array then .slice else .int⟩

structure Resolution where
  site : Site
  block : Nat
  indexId : Nat
  baseId : Nat
  keyId : Nat
  base : Symbol
  key : Option Symbol
  constant : Option Int
  deriving Repr, DecidableEq

def resolveUse (src : Bytes) (w : Wire) (t : Table) (scopes : List Nat)
    (i : Nat) : Option Bind := do
  search t (← readName src w i) scopes

def resolveIndex (src : Bytes) (ns : List Cached) : Option Resolution := do
  let w := ns.map fun n => Row.mk n.kind n.pos n.parent n.ident n.op 0 ⟨n.roles,[]⟩
  let ls := ns.map Cached.links
  let ix ← one (w.zipIdx.filterMap fun (n,i) => if n.kind == "Index" then some i else none)
  let ret ← up w ix "Return"
  let block ← up w ret "Block"
  let owner ← up w block "Procedure"
  let sig ← role w ls owner "type"
  let args ← role w ls sig "params"
  let fields ← (children w args).mapM (symbols src w ls owner)
  let t := fields.flatten.zipIdx
  guard (t.map (·.1.name)).Nodup
  let atUse := resolveUse src w t [block,owner,0]
  let b ← role w ls ix "expr"
  let j ← role w ls ix "index"
  let (base,slot) ← atUse b
  let key ← w[j]?
  let (bound,sym,value,dispatchKey) ← if key.kind == "Unary" then do
      let lit ← w[← role w ls j "expr"]?
      let ds := field src lit.span
      guard (lit.kind == "Literal" && lit.op == "integer" && key.op == "-" &&
        field src key.span == 45::ds && ds.all digit && !ds.isEmpty)
      let n := ds.foldl (fun a d => a*10 + (d-48)) 0
      let v := -Int.ofNat n
      some (Bound.negative ds,none,some v,Key.fixed v)
    else do
      let (s,k) ← atUse j
      guard (s.ty == .int)
      some (Bound.variable s.name k,some s,none,Key.formalInt)
  let result ← role w ls sig "results"
  let fnName ← one (← group w ls (← up w owner "Declaration") "names")
  let name ← readName src w fnName
  let span := (← w[ix]?).span
  let bindings := t.reverse.map fun (s,k) => (s.name,k,s.ty)
  let site : Site := ⟨(← w[block]?).span.1+1,span.1,span.2,key.span.1,name,
                       bindings,base.name,slot,bound⟩
  let storage := if base.ty == .slice then Storage.slice else Storage.scalar
  let ctx : Context := ⟨storage, dispatchKey, (children w result).length,
    (← group w ls ret "values").length,true,false,false,false,false,false,false,false⟩
  let selected ← choose ctx (some site)
  return ⟨selected,block,ix,b,j,base,sym,value⟩

def witness (e : Example) := resolveIndex (raw e) (snapshot (ThorIndexRows.rows e))

set_option maxRecDepth 60000
set_option maxHeartbeats 12000000

theorem agrees (e : Example) :
    (witness e).map Resolution.site = some (expected e) := by
  cases e <;> decide +kernel

theorem dispatches (e : Example) :
    (witness e).map Resolution.site =
      ThorIndexProduction.issue (raw e) (snapshot (ThorIndexRows.rows e)) := by
  rw [agrees,ThorIndexProduction.both,enters]

end ThorIndexResolve
