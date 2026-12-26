import ThorDelivery
import ThorServiceInput

/- A value crosses both a package and a phase boundary. Reuse the scalar
   binding reader and the runtime builder, with the *same* value, source,
   insertion offsets and namespace. The candidate supplies no intermediate. -/
namespace ThorPipeline
open ThorInput (Bytes word applyEdits)
open ThorDelivery (Request bytes)
open ThorPackage (Output join)
open ThorRunPackage (Project linked invoked)
open ThorRunOutput (pre links emitCall)
open ThorServiceInput (fmtExpr fmtEnd plain formatName builder)
open ThorReuse (Inputs covered derive fresh)

structure Plan where
  project : Project
  start : Nat
  a : Bytes
  b : Bytes

-- The reader consumes a closed statement suffix. The normalized discard
-- exists only to parse the binder. Neither its bytes nor its offsets are
-- used for the service, the output file or the input to the cache model.
def read (r : Request) (salts : List Bytes) : Option Plan := do
  let f::fs := r.files | none
  let []::[125]::_::line::expr::rest := (f.raw.splitOn 10).reverse | none
  let before := List.intercalate [10] rest.reverse
  let stem := before ++ [10] ++ expr
  let head := stem ++ word "\n    s := "
  let text := line.drop (word "    s := f\"").length
  let a := text.takeWhile (· != 123)
  let b := (text.drop (a.length+3)).takeWhile (· != 34)
  guard (plain a && plain b && (word "    x := #run ").isPrefixOf expr &&
    f.raw == head ++ fmtExpr a b ++ fmtEnd)
  let tmp := {f with raw := stem ++ word "\n    _ = x\n}\n"}
  let p ← ThorRunPackage.read r.config (tmp::fs) salts r.context.assets r.observations
  let q := p.entry.plan
  let .call site := q.job.expr | none
  guard (site.explicit && !q.defn.fn && q.job.body.shape == .scalar &&
    q.main == before.length && q.start == before.length+1+(word "    x := ").length &&
    q.stop == stem.length)
  let real := {p with entry := {p.entry with src := f.raw}}
  return ⟨real,head.length,a,b⟩

def inputs (r : Request) (p : Plan) : Inputs :=
  ThorRunInput.inputs r.context.env p.project.entry p.project.units r.context.assets

def render (p : Plan) (n : Nat) : Option Bytes := do
  let u := p.project.entry
  let h : ThorRunOutput.Hints := ⟨p.project.salt,[]⟩
  let q := u.plan
  let .call site := q.job.expr | none
  guard (ThorCallInput.hex 12 h.salt)
  let k := pre h
  let decl := [10] ++ (builder k p.start p.a p.b).dropLast
  let call := emitCall u.src h site ⟨.scalar,[n]⟩ true
  let capture := formatName k p.start p.a p.b ++ word "(&(x))"
  let code ← applyEdits u.src 0 (u.imports ++
    [⟨q.main,q.main,decl⟩,⟨q.start,q.stop,call⟩,
     ⟨p.start,p.start+(fmtExpr p.a p.b).length,capture⟩])
  return code ++ links k false true false ++ word "\nimport " ++ k ++
    word "format \"__thor_runtime:format\"\n"

def scalar (r : Request) (p : Plan) : Option Nat := do
  let .folded ⟨.scalar,[n]⟩ := derive (inputs r p) | none
  guard (n < 2^63)
  return n

def check (r : Request) (os : List Output) (salts : List Bytes) : Bool :=
  match read r salts, os with
  | some p, o::tail =>
    match scalar r p with
    | none => false
    | some n =>
      linked p.project && covered (inputs r p) &&
        r.context.env.target == join r.config.system r.config.arch &&
        p.project.path == o.path && decide (p.project.outputs = bytes tail) &&
        decide (render p n = some o.raw)
  | _,_ => false

def Bound (r : Request) (os : List Output) (salts : List Bytes) : Prop :=
  ∃ p o tail n, read r salts = some p ∧ os = o::tail ∧
    covered (inputs r p) ∧ r.context.env.target = join r.config.system r.config.arch ∧
    p.project.path = o.path ∧ p.project.outputs = bytes tail ∧
    (∀ a, p.project.origin = some a → ∀ x,
      p.project.entry.plan.job.body.spec x = ⟨.scalar,[a.call x]⟩) ∧
    fresh (inputs r p) = .folded ⟨.scalar,[n]⟩ ∧ n < 2^63 ∧
    render p n = some o.raw ∧
    ∀ record showInt, ThorReuse.use (inputs r p) record = .folded ⟨.scalar,[n]⟩ ∧
      ThorServices.formatWrites showInt n p.a p.b = p.a ++ showInt n ++ p.b

theorem result {r p n} (ok : scalar r p = some n) :
    fresh (inputs r p) = .folded ⟨.scalar,[n]⟩ ∧ n < 2^63 := by
  simp only [scalar,ThorReuse.cold,guard,Option.bind_eq_bind,Option.bind] at ok
  split at ok <;> simp_all
  split at ok <;> simp_all

theorem composed {r os salts} (ok : check r os salts) : Bound r os salts := by
  unfold check at ok
  split at ok
  · rename_i p o tail rd
    split at ok
    · contradiction
    · rename_i n value
      obtain ⟨answer,limit⟩ := result value
      simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
      obtain ⟨⟨⟨⟨⟨link,closed⟩,target⟩,path⟩,outputs⟩,text⟩ := ok
      exact ⟨p,o,tail,n,rd,rfl,closed,target,path,outputs,invoked link,answer,limit,text,
        fun record _ => ⟨(ThorReuse.warm _ record).trans answer,ThorServices.formatted ..⟩⟩
  · contradiction

end ThorPipeline
