import MsEntry
import CleanupCaseChecks

namespace Practical.Memory.ImageChecks
open PartC Production Production.Standard Production.Standard.General
open History Safety Flow Practical.Cleanup Program Cases Practical.Calls Practical.CheckedFn
open Practical.Memory.Image
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 4500000

def raw := claim empty 7 13 (payload 32)
def row := issued raw.1 7
def short : Handle := {row with window := {row.window with size := 2, owner := none, base := {row.window.base with offset := 3}}}
def text : Header := ⟨.text,1,2,2,some short⟩
def str : Image.Image := .indirect text (.bytes 2)
def large : Header := ⟨.buffer,8,2,4,some row⟩
def vector : Image.Image := .indirect large (.bytes 16)
def cells : Value := ⟨"[]string",List.replicate 32 0,
  [(16,short.window.base),(0,short.window.base)]⟩
def table := claim raw.2 8 19 cells
def rows : Header := ⟨.slice,16,2,2,some (issued table.1 8)⟩
def record := Image.Image.pair (.bytes 8) (.indirect rows (.pair str str))

-- layout
#guard validate table.2 record && (args record == [view rows (issued table.1 8),
  view text short,view text short]) &&
  validate raw.2 vector && validate empty (.indirect ⟨.slice,4,0,0,none⟩ (.bytes 0)) &&
  !(validate raw.2 (.indirect {large with count := 5} (.bytes 40))) &&
  !(validate raw.2 (.indirect {large with capacity := 2} (.bytes 16))) &&
  !(validate raw.2 (.indirect {large with kind := .slice} (.bytes 16))) &&
  !(validate raw.2 (.indirect {text with width := 2} (.bytes 4))) &&
  !(validate empty (.indirect {text with origin := none} (.bytes 2)))

-- provenance
#guard !(validate table.2 (.indirect rows (.bytes 32))) &&
  !(validate table.2 (.indirect rows (.pair str (.bytes 16)))) &&
  !(validate table.2 (.indirect rows (.pair str
    (.indirect {text with origin := some {short with epoch := some 25}} (.bytes 2))))) &&
  !(validate (retire table.2 row.window.base) record) &&
  !(validate (retire table.2 table.1.base) record) &&
  !(validate (claim (retire table.2 row.window.base) 7 13 (payload 32)).2 record)

def cols := [(text,Image.Image.bytes 2),(large,Image.Image.bytes 16)]
-- columns
#guard soa raw.2 2 cols && !(soa raw.2 3 cols) &&
  !(soa raw.2 2 [(text,.bytes 2),({large with count := 1},.bytes 8)]) &&
  !(soa (retire raw.2 row.window.base) 2 cols)

def test (a : Image.Image) (f : Cmd) :=
  validate table.2 a && Activation.accepts ⟨table.2,args a⟩ false {cmd := f}

-- readOnly
#guard test record (seq [touch first,touch second,touch dest]) &&
  !(test record (free second)) && !(test record (.action (.install dest first))) &&
  test vector (.action (.read first 8 8)) &&
  !(test vector (.action (.read first 16 1))) &&
  !(test record (.thenDo (.action (.read dest 1 2)) .trap)) &&
  test record (.thenDo .trap (free second)) &&
  !(test record (publish [second]))

theorem unbounded :
    Coverage.accept (Reader.reader table.2) ∧ Reader.admissible table.2 (view text short) := by
  apply Entry.reader ⟨table.2,record⟩
  · simp [table,raw,claim,empty,Fresh]
  · simp [table,raw,claim,empty,Reader.prior]
  · decide +kernel
  · exact .right (.nested (.right (.head (v := short) rfl)))
  · decide +kernel

end Practical.Memory.ImageChecks
