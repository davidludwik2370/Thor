import ThorElabFields

/- Compile dependent type and constant formals in declaration order.
   The environment contains only earlier parameters. The default branch
   is unreachable when an explicit argument is present. -/
namespace ThorElabGeneric
open ThorFrontInfer (Ty Bindings substitute)
open ThorLocalTyping (unpack)
open ThorFrontConstant (Term)
set_option maxHeartbeats 2000000

def resolve (native : Bool) (bs : Bindings) :=
  if native then ThorElabTypes.canonical bs else ThorFrontWhere.identityOf bs

theorem same (bs) : resolve true bs = resolve false bs := by
  funext t; exact ThorElabTypes.identityOf bs t

def label (i : Nat) (s : String) := if s == "" || s == "_" then "v" ++ toString i else s

def spine : List (String × Ty) → Ty
  | [] => .endArgs
  | (n,t)::xs => .arg n t (spine xs)

def members : Ty → Option (List (String × Ty))
  | .endArgs => some []
  | .arg n t xs => ((n,t) :: ·) <$> members xs
  | _ => none

theorem fields (xs) : members (spine xs) = some xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [spine,members,ih]

theorem distinct {xs ys} (h : spine xs = spine ys) : xs = ys := by
  have a := fields xs
  rw [h,fields] at a
  exact (Option.some.inj a).symm

def rows (names : List String) (ts : List Ty) :=
  (names.zip ts).zipIdx.map (fun ((n,t),i) => (label i n,t))

def resultType (names : List String) (ts : List Ty) : Option Ty := do
  guard (names.length == ts.length)
  match ts with
  | [] => none
  | [t] => return t
  | _ =>
    let fs := rows names ts
    guard (fs.map Prod.fst).Nodup
    return .record "@results" (spine fs)

theorem single (t n) : resultType [n] [t] = some t := rfl

theorem grouped {ns a b ts t} (ok : resultType ns (a::b::ts) = some t) :
    let fs := rows ns (a::b::ts)
    t = .record "@results" (spine fs) ∧ (fs.map Prod.fst).Nodup ∧
    ns.length = (a::b::ts).length := by
  simp [resultType,guard,Option.bind_eq_some_iff] at ok
  exact ⟨ok.2.2.symm,ok.2.1,ok.1⟩

-- A result query consumes a type signature and ordered names, never a
-- runtime procedure or argument expression.
def query (cb : Ty) (args : List Ty) (labels : List String) : Option Ty := do
  let .arg kind ins outs := cb | none
  guard (kind == "proc" || kind == "fn")
  guard (unpack ins == some args)
  resultType labels (← unpack outs)

theorem namedQuery (ins outs ns) :
    query (ThorLocalTyping.signature ins outs) ins ns = resultType ns outs := by
  simp [query,ThorLocalTyping.signature,ThorLocalTyping.unpackPack,guard]

inductive Default where
  | required
  | asType (t : Ty)
  | outputs (cb : Ty) (args : List Ty) (names : List String)
  | value (expr : Term)
  deriving DecidableEq, Repr

structure Param where
  name : String
  -- none is a type parameter. Some t requires a compile-time value of t.
  valueType : Option Ty := none
  fallback : Default := .required
  deriving DecidableEq, Repr

def fallback (native : Bool) (bs : Bindings) : Default → Option Ty
  | .required => none
  | .asType t => resolve native bs t
  | .value e => ThorFrontConstant.encode <$> ThorFrontConstant.eval bs e
  | .outputs f args ns => do
    query (← resolve native bs f) (← args.mapM (resolve native bs)) ns

def choose (native : Bool) (bs explicit inferred : Bindings) (p : Param) :=
  let read := if native then ThorElabTypes.slot else fun b x => List.lookup x b
  match read explicit p.name with
  | some t => some t
  | none => read inferred p.name <|> fallback native bs p.fallback

theorem supplied {bs ex inf p t} (ok : List.lookup p.name ex = some t) :
    choose false bs ex inf p = some t := by simp [choose,ok]

theorem omitted {bs ex inf p}
    (no : List.lookup p.name ex = none) (free : List.lookup p.name inf = none) :
    choose false bs ex inf p = fallback false bs p.fallback := by simp [choose,no,free]

theorem choice (bs ex inf p) : choose true bs ex inf p = choose false bs ex inf p := by
  simp [choose,ThorElabTypes.nearest]
  cases p.fallback <;> simp [fallback,same]

def check (bs : Bindings) (p : Param) (t : Ty) : Option Ty := do
  match p.valueType with
  | none =>
    guard (ThorFrontConstant.decode t).isNone
    guard (t != .atom "nil" true)
    ThorFrontWhere.normalize t
  | some ty =>
    let v ← ThorFrontConstant.decode t
    guard (ThorFrontConstant.fits (← substitute bs ty) v)
    return t

def fill (native : Bool) (ex inf : Bindings) : Bindings → List Param → Option Bindings
  | bs,[] => some bs
  | bs,p::ps => do
    guard (bs.lookup p.name).isNone
    let t ← choose native bs ex inf p
    let checked ← check bs p t
    fill native ex inf ((p.name,checked)::bs) ps

theorem order (ex inf bs ps) : fill true ex inf bs ps = fill false ex inf bs ps := by
  induction ps generalizing bs with
  | nil => rfl
  | cons p ps ih => simp only [fill,choice,ih]

theorem prefixBindings {b ex inf bs ps out} (ok : fill b ex inf bs ps = some out) :
    out.map Prod.fst = (ps.map Param.name).reverse ++ bs.map Prod.fst := by
  induction ps generalizing bs with
  | nil => cases ok; simp
  | cons p ps ih =>
    simp only [fill,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,_,_,_,step⟩ := ok
    simpa using ih step

theorem preserves {b ex inf bs ps out name t} (ok : fill b ex inf bs ps = some out)
    (prior : List.lookup name bs = some t) : List.lookup name out = some t := by
  induction ps generalizing bs with
  | nil => cases ok; exact prior
  | cons p ps ih =>
    simp only [fill,guard,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,free,_,_,_,_,step⟩ := ok
    apply ih step
    have h : name ≠ p.name := by
      intro same
      rw [same] at prior
      simp [prior] at free
    simp [List.lookup,prior,beq_eq_false_iff_ne.mpr h]

end ThorElabGeneric
