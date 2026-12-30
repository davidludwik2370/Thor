import MsFragment
import CleanupCaseChecks

namespace Practical.Memory.Mirror
open PartC Production Production.Standard Flow Vetting
open Production.Standard.General Practical.Verdicts Practical.Cleanup Program Cases
set_option autoImplicit false

-- Input packets contain syntax choices only. The observed value is the
-- tag of the backing plus the offset. Live allocations holding identical
-- data are still distinct storage generations.
inductive Result where
  | success (value : Nat)
  | readFault | releaseFault | gap
  deriving DecidableEq

def supported : Option Access → Bool
  | some (.read _ _ n) => n == 1
  | _ => true

def nextValue (previous : Option Nat) : Option Access → Option Nat
  | some (.read w i _) => some (previous.getD 0 + w.base.object + w.base.offset + i)
  | _ => previous

def failed : Option Access → Result
  | some (.read ..) => .readFault
  | some (.release ..) => .releaseFault
  | _ => .gap

def measure : Nat → Fragment.Point → Option Nat → Result
  | 0,_,_ => .gap
  | n+1,q,value =>
    if fork q.2 then .gap else
    match Path.action (m := machine) q 0 with
    | .inl (.returned _) =>
      match value with
      | some x => if q.1.shared.objects.isEmpty then .success x else .gap
      | none => .gap
    | .inl _ => .gap
    | .inr e =>
      if !passes q.1 e.access then failed e.access
      else if (Fragment.ticket q e && e.access.all (Rights.check .statement {} q.1)) && supported e.access then
        measure n e.after (nextValue value e.access)
      else .gap

theorem successful {fuel q value x} (done : measure fuel q value = .success x) :
    Fragment.scan (fun _ => false) fuel q := by
  induction fuel generalizing q value with
  | zero => contradiction
  | succ n ih =>
    simp only [measure] at done
    split at done
    · contradiction
    rename_i silent
    simp only [Fragment.scan, Bool.eq_false_iff.mpr silent, Bool.not_false,Bool.true_or,Bool.and_true]
    split at done <;> rename_i step
    · rw [step]; rfl
    · contradiction
    · rw [step]
      split at done
      · unfold failed at done
        split at done <;> contradiction
      · split at done
        · rename_i ok
          exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp ok).1,ih done⟩
        · contradiction

theorem covered {fuel q value x} (done : measure fuel q value = .success x) :
    Cut.walk Fragment.choices (fun _ => False) fuel q :=
  by simpa using Fragment.summary (heads := fun _ => false) (successful done)

def a := Place.local 0
def b := Place.local 1
def y := Place.local 2
def slot : Nat → Place
  | 0 => .local 3
  | 1 => .row 3 1
  | _ => .row 4 0

def alloc (p : Place) (tag : Nat) : Cmd := .action (.alloc p tag 3)
def borrow (d p : Place) (i : Nat) : Cmd := .action (.borrow d p i (3-i))

def instruction (x : Place) (bits : Nat) : Option Cmd := do
  let code := bits / 18
  let mask := bits / 6 % 3
  let src := if (bits / 3) % 2 == 0 then a else b
  let off := bits % 3
  let assign := borrow y src off
  let swap := Order.Code.action (Action.bind [some x,some y] [y,x])
  let body ← match code with
    | 0 => some (borrow x src off)
    | 1 => some (bind y x)
    | 2 => some swap
    | 3 => some (seq [borrow (.local 5) src off,bind x (.local 5),.action (.erase (.local 5))])
    | 4 => some (seq [.register (.bind [some x] [y]),assign])
    | 5 => some (seq [free src,alloc src 31])
    | 6 => some (seq (List.replicate (off+1) swap))
    | 7 => some assign
    | 8 => some (bind x y)
    | _ => none
  return if mask == 2 then .scope body else .flag 0 (mask == 0) (.scope body) .skip

-- All four reader shapes perform exactly one read of element zero.
-- Their selection, specialization and code generation are checked by
-- separate production comparisons. Layouts here use one byte per element.
def program (packet : List Nat) (flag : Bool) : Option Cmd := do
  let shape::reader::drop::order::ops := packet | none
  guard (shape < 3 && reader < 4 && drop < 2 && order < 3 && !ops.isEmpty)
  let x := slot shape
  let steps ← ops.mapM (instruction x)
  let firstDrop := if drop == 0 then a else b
  let lastDrop := if drop == 0 then b else a
  let delay := Order.Code.register (Action.read x 0 1)
  let visit := match order with
    | 0 => seq [free firstDrop,touch x]
    | 1 => .scope (seq [delay,later firstDrop])
    | _ => .scope (seq [later firstDrop,delay])
  return seq ([alloc a 11,alloc b 21,borrow x a 1,borrow y b 1,.action (.mark 0 flag)] ++
    steps ++ [visit,free lastDrop])

def run (packet : List Nat) (flag : Bool) : Result :=
  match program packet flag with
  | none => .gap
  | some cmd => measure 384 (beginAt empty {} cmd) none

def text : Result → String
  | .success i => toString i
  | .readFault => "read"
  | .releaseFault => "release"
  | .gap => "gap"

def rows (filename : System.FilePath) : IO Unit := do
  for (line,i) in (← IO.FS.lines filename).zipIdx do
    let some packet := (line.splitOn " ").mapM String.toNat? | throw (IO.userError "bad memory packet")
    IO.println s!"mixed {i} {text (run packet true)} {text (run packet false)}"

end Practical.Memory.Mirror
