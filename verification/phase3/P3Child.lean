import P3RetryPath
import P3Provision

/- The status comes from an invocation of the selected native compiler,
   not from a success or retry oracle. The decoded rows are the projection
   of compiler_output::decode. Native process and decoder correspondence
   are external and implementation duties respectively. -/
namespace Production.Delivery.Child
open PartC Routing
open ThorInput (Bytes)
open ThorShipCall (Call)
set_option autoImplicit false

inductive Status where
  | exit (code : Int)
  | unixSegmentation
  | abnormal
  deriving DecidableEq

structure Capture where
  status : Status
  stdout : Bytes := []
  stderr : Bytes := []
  timedOut : Bool := false
  oversized : Bool := false
  deriving DecidableEq

structure Row where
  kind : String
  -- File availability and an integer offset are independent in Odin
  -- diagnostics. A missing offset does not make an error unlocated.
  file : Option String
  offset : Option Nat
  messages : List String
  deriving DecidableEq

def Row.located (r : Row) := r.kind == "error" && r.file.isSome

-- Explicit character operations keep the classification reducible by
-- the kernel, including Rust trim_start's Unicode White_Space characters.
def whitespace (c : Char) :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || (8192 ≤ n && n ≤ 8202) ||
    [32,133,160,5760,8232,8233,8239,8287,12288].contains n

def contains (part : List Char) : List Char → Bool
  | [] => part.isEmpty
  | c::cs => part.isPrefixOf (c::cs) || contains part cs

def has (s : List Char) (part : String) := contains part.toList s

def duplicate (s : List Char) :=
  (has s "duplicate symbol" && has s "::" && has s ":proc(") ||
  ("Error(031):".toList.isPrefixOf (s.dropWhile whitespace) && has s
    ".obj: relocating against symbol that is in a removed section (symbol: .rdata, reloc-section: .text ")

def collision (rows : List Row) :=
  !rows.any Row.located &&
  rows.any fun r => r.messages.any fun m => (m.toList.splitOn '\n').any duplicate

def reporting (c : Call) :=
  c.2.1.any fun s => s.startsWith "-show-" || s.startsWith "-export-" ||
    s == "-build-diagnostics" || s == "-print-linker-flags"

-- The ordinary build driver uses Duration::ZERO (no deadline).
-- A cancelled call cannot continue. Bounded helper deadlines are a
-- different context and do not authorize replaying user execution.
def retrySerial (raw : Bool) (c : Call) (r : Capture) :=
  !raw && r.status == .unixSegmentation && !r.timedOut && !r.oversized &&
    r.stdout.isEmpty && r.stderr.isEmpty && serialAllowed c

def retryModule (raw : Bool) (c : Call) (r : Capture) (rows : List Row) :=
  !raw && !r.stderr.isEmpty && !c.2.1.contains "-use-single-module" &&
    (match r.status with | .exit n => n != 0 | _ => false) && collision rows

-- Only the two real children of this driver are candidates. The
-- verb, flags and file/package mode are already fixed by Routing.
inductive Choice where
  | serial | modules | finished | failed
  deriving DecidableEq

def choose (raw : Bool) (c : Call) (r : Capture) (rows : List Row) : Choice :=
  if retrySerial raw c r then .serial
  else if retryModule raw c r rows then .modules
  else if r.timedOut || r.oversized then .failed
  else match r.status with | .exit _ => .finished | _ => .failed

theorem serial {raw c r rows} :
    choose raw c r rows = .serial ↔ raw = false ∧ r.status = .unixSegmentation ∧
    r.timedOut = false ∧ r.oversized = false ∧ r.stdout = [] ∧ r.stderr = [] ∧ serialAllowed c := by
  suffices choose raw c r rows = .serial ↔ retrySerial raw c r from
    this.trans (by simp [retrySerial,and_assoc])
  unfold choose
  split
  · rename_i ok
    exact iff_of_true rfl ok
  · rename_i bad
    refine iff_of_false ?_ bad
    split <;> try decide
    split <;> try decide
    split <;> decide

theorem moduleSource {raw c r rows} (h : choose raw c r rows = .modules) :
    raw = false ∧ c.2.1.contains "-use-single-module" = false ∧
    (∃ n, r.status = .exit n ∧ n ≠ 0) ∧ ∀ row ∈ rows, row.located = false := by
  unfold choose at h
  split at h
  · contradiction
  split at h
  · rename_i ok
    simp only [retryModule,collision,Bool.and_eq_true,Bool.not_eq_true'] at ok
    refine ⟨ok.1.1.1.1,ok.1.1.2,?_,fun row mem => Bool.eq_false_iff.mpr (List.any_eq_false.mp ok.2.1 row mem)⟩
    have ended := ok.1.2
    split at ended <;> try contradiction
    exact ⟨_,by assumption,by simpa using ended⟩
  · split at h <;> try contradiction
    split at h <;> contradiction

end Production.Delivery.Child
