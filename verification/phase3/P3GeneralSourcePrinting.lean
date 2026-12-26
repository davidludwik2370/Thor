import P3GeneralSourceInterpolation
import P3GeneralFormatCalls

/- Projected native calls retain the written operand order, even when
   names put the width before the value. The shared formatting and
   output primitives receive only values, never unevaluated arguments. -/
namespace Production.Standard.General.Source.Raw.Slot.Print
open PartC (Site Effect)
open Sequence.Fold Control Resolved.Core
set_option autoImplicit false

structure Field where
  value : Site
  width : Option Site
  spec : Interpolation.Spec
  widthFirst : Bool

def Field.sites (f : Field) :=
  if f.widthFirst then f.width.toList ++ [f.value] else f.value :: f.width.toList

def Field.write (f : Field) (p : Site) (v w : Item) : Term Item :=
  .bind (operations.prim f.value (.renderField (f.width.getD p) f.spec) [v,w])
    (operations.prim p .buildText)

def Field.apply (f : Field) (p : Site) (xs : List Item) : Term Item :=
  match f.width,xs with
  | none,[v] => f.write p v (.data (.number 0))
  | some _,[a,b] => if f.widthFirst then f.write p b a else f.write p a b
  | _,_ => Resolved.malformed "helper arity"

-- An actual can deliver several positional arguments at once. Options
-- are single named arguments. Keep the original partition until after
-- evaluation, including the order of sep and flush.
inductive Stream where
  | out | err

def Stream.name : Stream → String
  | .out => "stdout"
  | .err => "stderr"

inductive Setting where
  | sep | flush
  deriving DecidableEq

def Setting.type : Setting → Ground
  | .sep => .native "string"
  | .flush => .native "bool"

structure Console where
  stream : Stream
  newline : Bool
  positional : List (List Ground) := []
  settings : List Setting := []

def Console.inputs (c : Console) :=
  c.positional ++ c.settings.map (fun s => [s.type])

def Console.select (key : String) : Option Console :=
  match key with
  | "core:fmt/print" => some ⟨.out,false,[],[]⟩
  | "core:fmt/println" => some ⟨.out,true,[],[]⟩
  | "core:fmt/eprint" => some ⟨.err,false,[],[]⟩
  | "core:fmt/eprintln" => some ⟨.err,true,[],[]⟩
  | _ => none

def Console.argument (c : Console) (label : Option String) (ts : List Ground) :
    Option Console := do
  let some name := label | do
    guard (c.settings.isEmpty && !ts.isEmpty)
    guard (ts.all fun ty => ["int","string","bool"].any fun n => ty == .native n)
    return {c with positional := c.positional ++ [ts]}
  let opt ← match name with
    | "sep" => some Setting.sep
    | "flush" => some Setting.flush
    | _ => none
  guard (!c.settings.contains opt && ts == [opt.type])
  return {c with settings := c.settings ++ [opt]}

structure Captured where
  values : List Item
  separator : Item
  flush : Bool

def Console.capture (c : Console) (xs : List Item) : Option Captured := do
  let count := c.positional.flatten.length
  guard (xs.length == count + c.settings.length)
  let opts := c.settings.zip (xs.drop count)
  let sep := (opts.lookup .sep).getD (.data (.record ⟨"string",[32],[]⟩))
  let .data (.flag flush) := (opts.lookup .flush).getD (.data (.flag true)) | none
  return ⟨xs.take count,sep,flush⟩

-- Standard file writes use a call-local 1024-byte bufio writer.
-- Model complete writes to the underlying stream. A chunk exceeding
-- the remaining space fills and flushes a nonempty buffer. From an
-- empty buffer a strictly oversized write goes directly to the stream.
def pending (used : Nat) (piece : ThorInput.Bytes) : Nat :=
  if used + piece.length ≤ 1024 then used + piece.length
  else if used == 0 then 0
  else
    let n := used + piece.length - 1024
    if n > 1024 then 0 else n

structure Output where
  written : ThorInput.Bytes
  count : Nat
  deriving DecidableEq

def deliver (flush : Bool) (chunks : List ThorInput.Bytes) : Output :=
  let bytes := chunks.flatten
  let held := if flush then 0 else chunks.foldl pending 0
  ⟨bytes.take (bytes.length - held),bytes.length⟩

theorem flushed (chunks : List ThorInput.Bytes) :
    deliver true chunks = ⟨chunks.flatten,chunks.flatten.length⟩ := by
  simp only [deliver, ite_true, Nat.sub_zero, List.take_length]

theorem accepted (flush : Bool) (chunks : List ThorInput.Bytes) :
    (deliver flush chunks).count = chunks.flatten.length ∧
    (deliver flush chunks).written <+: chunks.flatten := by
  exact ⟨rfl,List.take_prefix _ _⟩

-- The consumer reads the captured separator only where there is a
-- gap. No operand is reevaluated and a later option can change storage
-- behind an earlier string. Keep the byte count separate from the
-- stream effects, since discarding pending bytes does not undo a write.
def Console.run (c : Console) (p : Site) (xs : List Item) : Term Item :=
  match c.capture xs with
  | none => Resolved.malformed "output arguments"
  | some a =>
    Text.output p (fun rows =>
      let sent := deliver a.flush (rows ++ (if c.newline then [[10]] else []))
      let after := values [.data (.number (BitVec.ofNat 64 sent.count))]
      if !a.flush && sent.written.isEmpty then after
      else .action (.advance p (Effect.io c.stream.name sent.written) after))
      (List.intersperse a.separator a.values) []

inductive Service where
  | helper (f : Field) (type : Ground)
  | console (call : Console)

def Service.inputs : Service → List (List Ground)
  | .helper f t => f.sites.map fun x => [if x == f.value then t else .native "int"]
  | .console c => c.inputs

def Service.output : Service → Ground
  | .helper .. => .native "string"
  | .console .. => .native "int"

def Service.run (p : Site) (args : List (Term Item)) : Service → Term Item
  | .helper f _ => .bind (Control.ordered args) (f.apply p)
  | .console c => .bind (Control.ordered args) (c.run p)

theorem reverseWidth {f : Field} {w : Site} (width : f.width = some w)
    (early : f.widthFirst) (p : Site) (a b : Item) :
    f.sites = [w,f.value] ∧ f.apply p [a,b] = f.write p b a := by
  simp [Field.sites,Field.apply,width,early]

theorem written {program : Project Item} {args h n effects xs k m result tail t i}
    {p : Site} {f : Field} (ty : Ground)
    (read : Runs program (Control.ordered args) h n effects (.normal xs) k m)
    (finish : Runs program (f.apply p xs) k m tail result t i) :
    Runs program (Service.run p args (.helper f ty)) h n (effects ++ tail) result t i := by
  exact Control.bind (b := f.apply p) read finish

end Production.Standard.General.Source.Raw.Slot.Print
