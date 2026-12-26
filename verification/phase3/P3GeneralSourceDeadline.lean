import P3GeneralSourceSample
import P3GeneralDigits
import P3GeneralBinary

/- A host deadline is a duration in seconds. Parse the ordinary decimal
   option once per occurrence, including occurrences later overridden.
   Thor literals have additional spellings which the CLI does not accept. -/
namespace Production.Standard.General.Source.Raw.Deadline
open PartC (Platform Site)
open Compile
set_option autoImplicit false

def nanos (word : String) : Option Nat := do
  guard (!word.contains '_' && !word.contains '(')
  let d ← Exact.decimal word.toList
  let significant := (d.before ++ d.after).dropWhile (· == 0)
  if significant.isEmpty then return 0
  let order := d.scale + (significant.length : Int) - d.after.length - 1
  -- Avoid constructing powers of ten for extreme exponents. Binary64
  -- underflows to signed zero below this bin. Duration has u64 seconds.
  if order < -324 then return 0
  guard (order < 20)
  let q ← Floating.round d.exact
  if q == 0 then return 0
  guard (d.polarity == 1)
  let count := Formatting.nearestEven (q.num.natAbs * 1000000000) q.den
  guard (count < 2^64 * 1000000000)
  return max 1 count

def limit (c : Argv.Command) : Option Nat :=
  c.options.foldlM (fun prior f =>
    if f.head = "--run-timeout" then f.operand.bind nanos else some prior) 0

-- For a fixed environment use its independent service record. At the
-- first poll at or beyond this deadline, how many transitions of this
-- execution have been serviced? Polling observes completion before
-- expiration. An execution completed earlier includes its final tick.
-- The count is never derived from a proof search or a test witness.
def slot (ordinal ns : Nat) := (ordinal + ns)^2 + ordinal

theorem separate {i j n m} (same : slot i n = slot j m) : i = j ∧ n = m := by
  have lower {a b x y : Nat} (h : a + x < b + y) : slot a x < slot b y := by
    have le := Nat.mul_self_le_mul_self (show a + x + 1 ≤ b + y from h)
    unfold slot
    simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at le ⊢
    omega
  have e : i + n = j + m := by
    rcases Nat.lt_trichotomy (i+n) (j+m) with lt|eq|gt
    · exact False.elim ((Nat.ne_of_lt (lower lt)) same)
    · exact eq
    · exact False.elim ((Nat.ne_of_lt (lower gt)) same.symm)
  unfold slot at same
  rw [e] at same
  omega

def expired (p : Site) : Cause := ⟨"comptime","host-timeout",p,[]⟩

def monitor (service : Nat → Nat) (ns : Nat) : Nat → Script → Script
  | _,.gap => .gap
  | _,.finish leaf => .finish leaf
  | n,.request site job next =>
    if (job.eval (service (slot n ns)) 0 job.initial).isSome then
      .request site job fun vs shared => monitor service ns (n+1) (next vs shared)
    else .finish (.invalid (expired site) [])

def apply (p : Platform) (cmd : Argv.Command) (s : Script) : Script :=
  match limit cmd with
  | none => .gap
  | some 0 => s
  | some ns => monitor p.budget ns 0 s

@[simp] theorem missing (p cmd) : apply p cmd .gap = .gap := by
  unfold apply
  cases limit cmd with
  | none => rfl
  | some n => cases n <;> rfl

theorem unlimited {cmd} (off : limit cmd = some 0) (p s) : apply p cmd s = s := by
  simp [apply,off]

theorem plain {cmd} (ok : (limit cmd).isSome) (p leaf) :
    apply p cmd (.finish leaf) = .finish leaf := by
  obtain ⟨n,h⟩ := Option.isSome_iff_exists.mp ok
  cases n <;> simp [apply,h,monitor]

end Production.Standard.General.Source.Raw.Deadline
