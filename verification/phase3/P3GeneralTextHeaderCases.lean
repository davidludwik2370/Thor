import P3GeneralPackCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 180000
set_option maxHeartbeats 450000000


def cap_simple : Files := [("main.thor",include_str "fixtures/caption-simple/main.thor")]
def cap_alias : Files := [("main.thor",include_str "fixtures/caption-alias/main.thor")]
def cap_default : Files := [("main.thor",include_str "fixtures/caption-default/main.thor")]
def cap_sixteen : Files := [("main.thor",include_str "fixtures/caption-sixteen/main.thor")]

theorem captionLayout :
    Obligations cap_simple (printed ["Card{live = true, title = \"Ada\", count = 3}","Ada 3 3 true"]) ∧
    Obligations cap_alias (printed ["Row{caption = \"\\u03c0\", age = 9}","true 2"]) ∧
    Obligations cap_default (printed ["Note{message = \"\", number = 0}","true 0","hello"]) ∧
    Obligations cap_sixteen (printed ["Box{label = \"0123456789abcdef\"}","16"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def cap_timing : Files := [("main.thor",include_str "fixtures/caption-timing/main.thor")]
def cap_pair : Files := [("main.thor",include_str "fixtures/caption-pair/main.thor")]
def cap_nestedswap : Files := [("main.thor",include_str "fixtures/caption-nestedswap/main.thor")]
def cap_repeat : Files := [("main.thor",include_str "fixtures/caption-repeat/main.thor")]

theorem captionOrder :
    Obligations cap_timing (printed ["R","L","Pair{left = \"L\", right = \"R\"}"]) ∧
    Obligations cap_pair (printed ["Names{a = \"north\", b = \"south\"}","Names{a = \"south\", b = \"north\"}","changed north north"]) ∧
    Obligations cap_nestedswap (printed ["Box{a = Part{tag = \"south\", id = 2}, b = Part{tag = \"north\", id = 1}}"]) ∧
    Obligations cap_repeat (printed ["b","a","b"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def cap_dynamic : Files := [("main.thor",include_str "fixtures/caption-dynamic/main.thor")]
def cap_mixed : Files := [("main.thor",include_str "fixtures/caption-mixed/main.thor")]
def cap_borrowed : Files := [("main.thor",include_str "fixtures/caption-borrowed/main.thor")]
def cap_empty : Files := [("main.thor",include_str "fixtures/caption-empty/main.thor")]

theorem captionHeaders :
    Obligations cap_dynamic (printed ["Entry{title = \"new\", n = 7}","Entry{title = \"entry 7\", n = 7}","true 7"]) ∧
    Obligations cap_mixed (printed ["Record{tag = \"other\", ready = true, data = [4, 5, 9]}","Record{tag = \"item\", ready = true, data = [4, 5, 9]}"]) ∧
    Obligations cap_borrowed (printed ["record 4"]) ∧
    Obligations cap_empty (printed ["Box{title = \"used\", note = \"\", n = 6}","Box{title = \"\", note = \"ok\", n = 6}"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def cap_ring : Files := [("main.thor",include_str "fixtures/caption-ring/main.thor")]
def cap_field : Files := [("main.thor",include_str "fixtures/caption-field/main.thor")]
def cap_length : Files := [("main.thor",include_str "fixtures/caption-length/main.thor")]
def cap_fill : Files := [("main.thor",include_str "fixtures/caption-fill/main.thor")]

theorem captionCalls :
    Obligations cap_ring (printed ["Entry{title = \"one\", n = 1}","Entry{title = \"two\", n = 2}","Entry{title = \"two\", n = 3}"]) ∧
    Obligations cap_field (printed ["first 1","second 1"]) ∧
    Obligations cap_length (printed ["5"]) ∧
    Obligations cap_fill (printed ["first second"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def cap_table : Files := [("main.thor",include_str "fixtures/caption-table/main.thor")]
def cap_nested : Files := [("main.thor",include_str "fixtures/caption-nested/main.thor")]
def cap_local : Files := [("main.thor",include_str "fixtures/caption-local/main.thor")]

theorem captionNesting :
    Obligations cap_table (printed ["[Name{short = \"red\", id = 8}, Name{short = \"blue\", id = 9}]","blue"]) ∧
    Obligations cap_nested (printed ["Box{title = \"x\", item = Part{tag = \"old\", amount = 19}}","Box{title = \"x\", item = Part{tag = \"café\", amount = 19}}","café 5"]) ∧
    Obligations cap_local (printed ["Row{tag = \"alpha\", n = 9}"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def cap_unicode : Files := [("main.thor",include_str "fixtures/caption-unicode/main.thor")]
def cap_escapes : Files := [("main.thor",include_str "fixtures/caption-escapes/main.thor")]
def cap_echo : Files := [("main.thor",include_str "fixtures/caption-echo/main.thor")]

theorem captionBytes :
    Obligations cap_unicode (printed ["Record{tag = \"a\\u03c0b\"}","4"]) ∧
    Obligations cap_escapes (printed ["Envelope{label = \"one\\ntwo\"}","7"]) ∧
    Obligations cap_echo (printed ["Card{label = \"new\"}","new"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

end Production.Standard.General.Reference.Surface.Tests
