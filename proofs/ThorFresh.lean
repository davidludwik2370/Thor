import ThorPayload
import ThorInput

/- Source meaning and independent execution of closed integer computations.
   Only the selected leaf has demand. A representation limit is an unsupported
   certificate, distinct from a selected call which fails during evaluation. -/
namespace ThorFresh
open ThorSemantics (Mode Demand Phase Request selectPhase)
open ThorInput (Bytes word decimal)
open ThorStorage (Tree promote flatten roots count)

inductive Step where
  | add (n : Nat) | mul (n : Nat) | square
  deriving DecidableEq, Repr

def Step.mean (x : Nat) : Step → Nat
  | .add k => x+k
  | .mul k => x*k
  | .square => x*x

def Step.exec (x : Nat) : Step → Nat
  | .add k => k+x
  | .mul k => k*x
  | .square => x^2

def run (x : Nat) : List Step → Nat
  | [] => x
  | a::as => run (a.mean x) as

def fits (x : Nat) : List Step → Bool
  | [] => x < 2147483648
  | a::as => x < 2147483648 && fits (a.mean x) as

theorem execute (as : List Step) (x : Nat) : as.foldl Step.exec x = run x as := by
  induction as generalizing x with
  | nil => rfl
  | cons a as ih =>
    rw [List.foldl_cons,ih,run]
    cases a <;> simp [Step.exec,Step.mean,Nat.add_comm,Nat.mul_comm,Nat.pow_two]

theorem portable (as : List Step) (x : Nat) (ok : fits x as) :
    x < 2147483648 ∧ run x as < 2147483648 := by
  induction as generalizing x with
  | nil => simpa [run,fits] using ok
  | cons a as ih =>
    simp [fits] at ok
    exact ⟨ok.1,(ih _ ok.2).2⟩

inductive Shape where
  | scalar | array | slice | rows
  deriving DecidableEq, Repr

structure Body where
  shape : Shape
  fields : List (List Step)
  trapZero : Bool := false
  deriving DecidableEq, Repr

structure Value where
  shape : Shape
  fields : List Nat
  deriving DecidableEq, Repr

def Body.valid (b : Body) (x : Nat) :=
  !b.fields.isEmpty && (b.shape != .scalar || b.fields.length == 1) && b.fields.all (fits x)

def Body.spec (b : Body) (n : Nat) : Value := ⟨b.shape,b.fields.map (run n)⟩
def Body.eval (b : Body) (n : Nat) : Value := ⟨b.shape,b.fields.map (·.foldl Step.exec n)⟩

theorem fields (b : Body) (n : Nat) : b.eval n = b.spec n := by
  simp [Body.eval,Body.spec,execute]

-- Canonical evaluation-cache value, without the transport checksum or key.
def integer (n : Nat) := word "{\"kind\":\"integer\",\"value\":\"" ++ decimal n ++ word "\"}"
def seq (array : Bool) (vs : List Bytes) :=
  word "{\"kind\":\"sequence\",\"nil\":false,\"storage\":\"" ++
    word (if array then "array" else "slice") ++ word "\",\"values\":[" ++
    List.intercalate [44] vs ++ word "]}"

def wire (v : Value) : Bytes :=
  match v.shape with
  | .scalar => integer (v.fields.headD 0)
  | .array => seq true (v.fields.map integer)
  | .slice => seq false (v.fields.map integer)
  | .rows => seq false (v.fields.map fun x => seq false [integer x])

-- The tag controls materialization. Neither a scalar nor a fixed array
-- owns backing storage. An outer slice of singleton rows owns each child.
def storage (v : Value) : Tree :=
  match v.shape with
  | .scalar | .array => .nil
  | .slice => .node (v.fields.map Int.ofNat) .nil .nil
  | .rows => .node [] (ThorPhase.rows v.fields) .nil

def restore (v : Value) := promote (fun _ => false) (storage v)

theorem separate (v : Value) (start : Nat) :
    let a := restore v start
    let b := restore v (start + count (storage v))
    flatten a = storage v ∧ flatten b = storage v ∧
    (roots a ++ roots b).Nodup := by
  simp only [restore,ThorStorage.rebuild,true_and]
  have join := List.range'_append (s := start) (m := count (storage v)) (n := count (storage v)) (step := 1)
  rw [Nat.one_mul] at join
  rw [join]
  exact List.nodup_range' 1 (by decide)

theorem row_release (xs : List Nat) (x y : Nat) (s : ThorSemantics.World) (ne : x ≠ y) :
    let a := (ThorPayload.reconstruct (xs.map Int.ofNat) x s).2
    let b := (ThorPayload.reconstruct (xs.map Int.ofNat) y a).2
    let t := (ThorSemantics.release x b).2
    t.heap.alive s.heap.live.length = false ∧ t.heap.alive (s.heap.live.length+1) ∧
      ThorSemantics.contents t ⟨s.heap.live.length+1,true⟩ = xs.map Int.ofNat :=
  (ThorPayload.independent (xs.map Int.ofNat) x y s ne).2.2.2

structure Site where
  arg : Nat
  explicit : Bool
  barrier : Bool
  start : Nat
  first : Nat
  stop : Nat
  deriving DecidableEq, Repr

inductive Selector where
  | literal (n : Nat) (patterns : List Nat)
  | debug (pattern : Bool)
  deriving DecidableEq, Repr

-- Demand ends at the first matching comparison, including within a case.
def tests (n : Nat) : List Nat → List Nat × Bool
  | [] => ([],false)
  | k::ks =>
    if n == k then ([k],true)
    else let (suffix,b) := tests n ks
         (k::suffix,b)

theorem stop (n : Nat) (pre post : List Nat) (h : n ∉ pre) :
    tests n (pre ++ n::post) = (pre ++ [n],true) := by
  induction pre with
  | nil => simp [tests]
  | cons k ks ih =>
    simp at h
    simp [tests,h.1,ih h.2]

theorem alternatives (n : Nat) (ks : List Nat) :
    (tests n ks).2 = ks.any (fun k => k == n) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    by_cases eq : k = n
    · simp [tests,eq]
    · simp [tests,eq,Ne.symm eq,ih]

inductive Branch where
  | call (s : Site)
  | choose (atByte : Nat) (selector : Selector) (yes no : Branch)
  deriving DecidableEq, Repr

def chosen (debug : Bool) : Selector → Bool
  | .literal n ks => (tests n ks).2
  | .debug pattern => debug == pattern

def select (d : Bool) : Branch → Site
  | .call s => s
  | .choose _ sel y n => if chosen d sel then select d y else select d n

-- Dual execution of the target's nested 'when' fallback chain.
def locate (d : Bool) : Branch → Site
  | .call s => s
  | .choose _ sel y n =>
    let skip := match sel with
      | .literal n ks => !(ks.any (fun k => k == n))
      | .debug b => b != d
    if skip then locate d n else locate d y

theorem active (d : Bool) (e : Branch) : locate d e = select d e := by
  induction e with
  | call => rfl
  | choose pos sel y n hy hn =>
    cases sel <;> simp [select,locate,chosen,hy,hn,alternatives] <;> grind

structure Job where
  body : Body
  fn : Bool
  constant : Bool
  expr : Branch
  deriving DecidableEq, Repr

def request (j : Job) (d : Bool) (m : Mode) (s : Site) : Request :=
  ⟨m,if s.explicit then .explicitRun else if j.constant then .constant else .optional,
    j.fn,s.explicit || j.fn || j.body.shape == .scalar || j.body.shape == .array,s.barrier,d⟩

inductive Result where
  | refused | failed | outside | residual (v : Value) | folded (v : Value)
  deriving DecidableEq, Repr

def interpret (j : Job) (s : Site) (p : Phase) (v : Value) :=
  match p with
  | .reject => Result.refused
  | .runtime => if j.body.valid s.arg && !j.body.trapZero then .residual v else .outside
  | .execute => if j.body.trapZero && s.arg == 0 then .failed
    else if j.body.valid s.arg then .folded v else .outside

def source (j : Job) (d : Bool) (m : Mode) :=
  let s := select d j.expr
  interpret j s (selectPhase (request j d m s)) (j.body.spec s.arg)

def evaluate (j : Job) (d : Bool) (m : Mode) :=
  let s := locate d j.expr
  interpret j s (selectPhase (request j d m s)) (j.body.eval s.arg)

theorem replay (j : Job) (d : Bool) (m : Mode) : evaluate j d m = source j d m := by
  simp [evaluate,source,active,fields]

theorem inactive (j : Job) (d : Bool) (m : Mode) (pos : Nat) (sel : Selector) (y n : Branch) :
    evaluate {j with expr := .choose pos sel y n} d m =
    source {j with expr := if chosen d sel then y else n} d m := by
  rw [replay]
  cases h : chosen d sel <;> simp [source,select,h,request,interpret]

theorem required (j : Job) (d : Bool) (m : Mode) (v : Value)
    (h : source j d m = .residual v) :
    (select d j.expr).explicit = false ∧ j.constant = false := by
  let s := select d j.expr
  have a : selectPhase (request j d m s) = .runtime := by
    unfold source at h
    cases p : selectPhase (request j d m s) <;> simp only [s] at p <;>
      simp [interpret,p] at h <;> grind
  have op : (request j d m s).demand = .optional := by
    exact Classical.byContradiction fun neq => ThorSemantics.mandatory _ neq a
  simp [request,s] at op
  split at op <;> simp_all

theorem no_retry (j : Job) (d : Bool) (m : Mode)
    (trap : j.body.trapZero) (n : (select d j.expr).arg = 0)
    (on : selectPhase (request j d m (select d j.expr)) = .execute) :
    evaluate j d m = .failed := by simp [replay,source,interpret,n,trap,on]

end ThorFresh
