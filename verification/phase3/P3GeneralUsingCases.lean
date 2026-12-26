import P3GeneralPackCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 180000
set_option maxHeartbeats 450000000

def ek_byvalue : Files := [("main.thor",include_str "fixtures/enum-byvalue/main.thor")]
def ek_byconst : Files := [("main.thor",include_str "fixtures/enum-byconst/main.thor")]
def ek_enumset : Files := [("main.thor",include_str "fixtures/enum-enumset/main.thor")]
def ek_two : Files := [("main.thor",include_str "fixtures/enum-two/main.thor")]
def ek_inner : Files := [("main.thor",include_str "fixtures/enum-inner/main.thor")]

theorem enumUsing :
    Obligations ek_byvalue (printed ["3 90 last"]) ∧
    Obligations ek_byconst (printed ["3"]) ∧
    Obligations ek_enumset (printed ["2"]) ∧
    Obligations ek_two (printed ["3 true"]) ∧
    Obligations ek_inner (printed ["Pair{x = 7, y = 8}"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def ek_address : Files := [("main.thor",include_str "fixtures/enum-address/main.thor")]
def ek_aliased : Files := [("main.thor",include_str "fixtures/enum-aliased/main.thor")]
def ek_delayed : Files := [("main.thor",include_str "fixtures/enum-delayed/main.thor")]
def ek_early : Files := [("main.thor",include_str "fixtures/enum-early/main.thor")]
def ek_relay : Files := [("main.thor",include_str "fixtures/enum-relay/main.thor")]

theorem enumBorrowed :
    Obligations ek_address (printed ["Pair{x = 2, y = 3}"]) ∧
    Obligations ek_aliased (printed ["Pair{x = 5, y = 3}"]) ∧
    Obligations ek_delayed (printed ["Pair{x = 8, y = 1}"]) ∧
    Obligations ek_early (printed ["Pair{x = 5, y = 6}"]) ∧
    Obligations ek_relay (printed ["Pair{x = 8, y = 3}"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def ek_explicitstar : Files := [("main.thor",include_str "fixtures/enum-explicitstar/main.thor")]
def ek_pointer : Files := [("main.thor",include_str "fixtures/enum-pointer/main.thor")]
def ek_self : Files := [("main.thor",include_str "fixtures/enum-self/main.thor")]
def ek_explicits : Files := [("main.thor",include_str "fixtures/enum-explicits/main.thor")]

theorem enumMutation :
    Obligations ek_explicitstar (printed ["Pair{x = 3, y = 2}"]) ∧
    Obligations ek_pointer (printed ["Pair{x = 3, y = 2}"]) ∧
    Obligations ek_self (printed ["Pair{x = 3, y = 2}"]) ∧
    Obligations ek_explicits (printed ["Record{side = 1, angle = 45, kind = \"ordinary\"}","Record{side = 2, angle = 20, kind = \"last\"}"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def ek_promoted : Files := [("main.thor",include_str "fixtures/enum-promoted/main.thor")]
def ek_promotion : Files := [("main.thor",include_str "fixtures/enum-promotion/main.thor")]
def ek_replaced : Files := [("main.thor",include_str "fixtures/enum-replaced/main.thor")]

theorem enumPromoted :
    Obligations ek_promoted (printed ["Record{side = 1, angle = 45, kind = \"ordinary\"}","Record{side = 3, angle = 60, kind = \"special\"}"]) ∧
    Obligations ek_promotion (printed ["Record{side = 1, angle = 45, kind = \"ordinary\"}","Record{side = 9, angle = 47, kind = \"last\"}"]) ∧
    Obligations ek_replaced (printed ["Record{side = 1, angle = 45, kind = \"ordinary\"}","Record{side = 8, angle = 32, kind = \"last\"}"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

end Production.Standard.General.Reference.Surface.Tests
