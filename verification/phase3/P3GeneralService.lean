import P3GeneralStage
import P3GeneralExact
import P3ValueHash
import P3ArenaDrain
import P3MapShapes

/- Helpers are reached by ordinary name resolution. Their value-level
   contracts apply at the selected declaration, not by text of a call.
   A callback below can be any source term, including an indirect call. -/
namespace Production.Standard.General.Services
open Control PartC
set_option autoImplicit false
variable {α : Type} {p : Project α}

def reduce (args : List (Term α)) (init : α) (step : α → α → α) :=
  collect args fun xs => values [xs.flatten.foldl step init]

theorem eager {args h n xs vs k j} (all : Arguments p args h n xs vs k j)
    (init step) : Runs p (reduce args init step) h n xs
      (.normal [vs.flatten.foldl step init]) k j := by
  simpa [reduce] using all.thenRun
    (f := fun ys => values [ys.flatten.foldl step init]) (finish _ _ _)

-- Read each element just before its callback. Later reads can see
-- earlier mutations to the backing through an unrelated alias.
inductive Select (α : Type) where
  | map
  | filter (keep : α → Bool)
def scan (mode : Select α) (apply : α → Term α) (push : α → Term α) :
    List (Term α) → Term α
  | [] => skip
  | read::rest => .bind read fun
    | [x] => .bind (apply x) fun
      | [y] => sequence (match mode with
        | .map => push y
        | .filter yes => if yes y then push x else skip) (scan mode apply push rest)
      | _ => Resolved.malformed "callback result arity"
    | _ => Resolved.malformed "element arity"

def orderedCopy (less : α → α → Bool) (input output : List α) :=
  output.Perm input ∧ output.Pairwise (fun a b => less b a = false)

theorem permutation {less : α → α → Bool} {xs ys} (ok : orderedCopy less xs ys) :
    ys.length = xs.length := ok.1.length_eq

def range (start stop step : Int) : List Int :=
  let diff := if step < 0 then start-stop else stop-start
  let stride := step.natAbs
  let n := if step = 0 then 0 else (diff.toNat + stride - 1) / stride
  (List.range n).map fun (i : Nat) => start + step * i

def extent : List (String × Sequence) → Option Nat
  | [] => none
  | (_,col)::cols => some (cols.foldl (fun n c => min n c.2.count) col.count)

def shorten (n : Nat) (col : String × Sequence) : Option (String × Sequence) := do
  return (col.1,← col.2.cut 0 n)

def zip (cols : List (String × Sequence)) : Option (List (String × Sequence)) := do
  guard ((cols.map Prod.fst).Nodup && cols.all fun c => !c.1.isEmpty)
  cols.mapM (shorten (← extent cols))

theorem column {n col out} (ok : shorten n col = some out) :
    col.1 = out.1 ∧ out.2.count = n ∧ out.2.stride = col.2.stride ∧
    out.2.backing.mutable = col.2.backing.mutable ∧
    sameAllocation out.2.backing.base col.2.backing.base ∧ out.2.backing.owner = none := by
  obtain ⟨w,cut,eq⟩ := Option.bind_eq_some_iff.mp ok
  change some (col.1,w) = some out at eq
  cases Option.some.inj eq
  obtain ⟨_,_,_,view,count,stride⟩ := Sequence.cutExact.mp cut
  have same := cannotAmplify view
  have writable : w.backing.mutable = col.2.backing.mutable := by
    unfold Window.project at view
    split at view
    · rw [← Option.some.inj view]
    · contradiction
  exact ⟨rfl,by simpa using count,stride,writable,same.1,same.2.1⟩

-- A single fixed input consumes the whole job. Other callbacks
-- receive the fields in declaration order and then apply ordinary
-- defaults/variadics. The packing of outputs uses result_type_of.
def unpack (arity : Nat) (variadic : Bool) (job : α) (fields : Option (List α)) :=
  if arity = 1 ∧ !variadic then some [job] else fields

def shape (fieldsOf : Ground → Option (List (String × Ground)))
    (rs : List (Result Ground)) (specified : Option Ground) :=
  match rs, specified with
  | _,none => (Application.fields rs).map Prod.fst |>.Nodup
  | [],some _ => False
  | [r],some t => t = r.type
  | _:: _::_,some t =>
    ∃ fs, fieldsOf t = some fs ∧ fs.map Prod.snd = rs.map Result.type

def packed (rs : List (Result Ground)) (specified : Option Ground) : Option Ground :=
  match rs with
  | [] => none
  | _ => specified.orElse fun _ => Application.query rs

theorem job (a : α) (fields) : unpack 1 false a fields = some [a] := rfl
theorem named (x y : Result Ground) (rest) :
    packed (x::y::rest) none = some (.aggregate "struct" (Application.fields (x::y::rest))) := rfl

-- The worker proof covers all legal schedules, including fallback on
-- failed task creation. rows contains the actual results by job, not a
-- proposed serialization of their effects.
theorem jobs {request workers log} (dispatch : ThorHelperWorkers.dispatch request = some workers)
    (run : ThorSchedule.Run (ThorHelperWorkers.bank request workers) log) (rows : Nat → α) :
    (log.filterMap ThorSchedule.index).Perm (List.range request.count) ∧
    (log.filterMap ThorSchedule.index).Nodup ∧
    ThorHelperWorkers.collect request.count rows log = ((List.range request.count).map rows).map some := by
  obtain ⟨_,all,once,inOrder,_⟩ := ThorHelperWorkers.execution rows dispatch run
  exact ⟨all,once,inOrder⟩

-- Restore the parent captured at creation. Body and unwind may both
-- perform effects. The exit value is preserved exactly.
def scope (parent : α) (openArena : α → Term α) (body : List α → Term α)
    (drain : α → List α → Term α) :=
  Term.bind (openArena parent) fun state => .ensure (body state) (fun _ => drain parent state)

theorem drains {parent : α} {create work close h n xs k j arena ys t l r zs u i}
    (init : Runs p (create parent) h n xs (.normal arena) k j)
    (runner : Runs p (work arena) k j ys r t l)
    (free : Runs p (close parent arena) t l zs (.normal []) u i) :
    Runs p (scope parent create work close) h n (xs ++ (ys ++ zs)) r u i :=
  bind init (unwind runner free)

-- Hashing inspects an ordered stream. Neither spare capacity nor
-- allocation identity is included in the bytes for text. A recursive
-- value traversal rejects a back-edge but can revisit a shared child
-- off the current ancestor chain. Pointers are address values.
inductive Token where
  | visit (r : Ref)
  | leave (r : Ref)
  | bytes (xs : ThorInput.Bytes)
  | rejected
  deriving DecidableEq

def stream : List Ref → List Token → Option ThorInput.Bytes
  | [],[] => some []
  | _::_,[] | _,.rejected::_ => none
  | stack,.bytes xs::ts => (stream stack ts).map (xs ++ ·)
  | stack,.visit r::ts => if stack.contains r then none else stream (r::stack) ts
  | [],.leave _::_ => none
  | x::stack,.leave r::ts => if x = r then stream stack ts else none

def hash (algorithm : ThorInput.Bytes → ValueHash.Word → ValueHash.Word)
    (seed : ValueHash.Word) (xs : List Token) :=
  (stream [] xs).map (fun bs => algorithm bs seed)
theorem chunked (seed : ValueHash.Word) (l r) :
    hash ValueHash.digest seed [.bytes l,.bytes r] = some (ValueHash.digest (l ++ r) seed) := by
  simp [hash,stream]

end Production.Standard.General.Services
