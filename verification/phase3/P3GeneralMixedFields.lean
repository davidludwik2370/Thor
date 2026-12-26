import P3GeneralPackCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 180000
set_option maxHeartbeats 450000000

def ek_projection : Files := [("main.thor",include_str "fixtures/enum-projection/main.thor")]
def ek_type : Files := [("main.thor",include_str "fixtures/enum-type/main.thor")]
def ek_display : Files := [("main.thor",include_str "fixtures/enum-display/main.thor")]
def ek_empty : Files := [("main.thor",include_str "fixtures/enum-empty/main.thor")]
def ek_compare : Files := [("main.thor",include_str "fixtures/enum-compare/main.thor")]
def ek_partialfields : Files := [("main.thor",include_str "fixtures/enum-partialfields/main.thor")]
def ek_reordered : Files := [("main.thor",include_str "fixtures/enum-reordered/main.thor")]

theorem enumSlots :
    Obligations ek_projection (printed ["1 45 ordinary"]) ∧
    Obligations ek_type (printed ["true true true"]) ∧
    Obligations ek_display (printed ["Record{side = 1, angle = 45, kind = \"special\"}"]) ∧
    Obligations ek_empty (printed ["Record{side = 0, angle = 0, kind = \"ordinary\"}"]) ∧
    Obligations ek_compare (printed ["true true true"]) ∧
    Obligations ek_partialfields (printed ["Record{side = 0, angle = 0, kind = \"special\"}"]) ∧
    Obligations ek_reordered (printed ["Record{side = 7, angle = 2.5, kind = \"last\"}"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def ek_replace : Files := [("main.thor",include_str "fixtures/enum-replace/main.thor")]
def ek_skip : Files := [("main.thor",include_str "fixtures/enum-skip/main.thor")]
def ek_take : Files := [("main.thor",include_str "fixtures/enum-take/main.thor")]
def ek_flip : Files := [("main.thor",include_str "fixtures/enum-flip/main.thor")]
def ek_compound : Files := [("main.thor",include_str "fixtures/enum-compound/main.thor")]
def ek_copy : Files := [("main.thor",include_str "fixtures/enum-copy/main.thor")]
def ek_immutable : Files := [("main.thor",include_str "fixtures/enum-immutable/main.thor")]

theorem enumReplace :
    Obligations ek_replace (printed ["Record{side = 3, angle = 60, kind = \"special\"}"]) ∧
    Obligations ek_skip (printed ["Record{side = 1, angle = 45, kind = \"ordinary\"}"]) ∧
    Obligations ek_take (printed ["Record{side = 3, angle = 60, kind = \"special\"}"]) ∧
    Obligations ek_flip (printed ["Record{side = 45, angle = 1, kind = \"last\"}"]) ∧
    Obligations ek_compound (printed ["Record{side = 3, angle = 43, kind = \"special\"}"]) ∧
    Obligations ek_copy (printed ["ordinary special 20 45"]) ∧
    Obligations ek_immutable (printed ["45 ordinary"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def ek_helper : Files := [("main.thor",include_str "fixtures/enum-helper/main.thor")]
def ek_relayed : Files := [("main.thor",include_str "fixtures/enum-relayed/main.thor")]
def ek_nested : Files := [("main.thor",include_str "fixtures/enum-nested/main.thor")]
def ek_packed : Files := [("main.thor",include_str "fixtures/enum-packed/main.thor")]
def ek_padded : Files := [("main.thor",include_str "fixtures/enum-padded/main.thor")]
def ek_aliasrecord : Files := [("main.thor",include_str "fixtures/enum-aliasrecord/main.thor")]

theorem enumRows :
    Obligations ek_helper (printed ["Record{side = 2, angle = 47, kind = \"last\"}"]) ∧
    Obligations ek_relayed (printed ["special"]) ∧
    Obligations ek_nested (printed ["last 3.5"]) ∧
    Obligations ek_packed (printed ["Row{yes = true, tag = \"active\", amount = -3, total = 9}"]) ∧
    Obligations ek_padded (printed ["Row{hint = 18, mode = \"low\", flag = true, weight = 4.25}"]) ∧
    Obligations ek_aliasrecord (printed ["ordinary special true"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def ek_duration : Files := [("main.thor",include_str "fixtures/enum-duration/main.thor")]
def ek_bigname : Files := [("main.thor",include_str "fixtures/enum-bigname/main.thor")]
def ek_fhalf : Files := [("main.thor",include_str "fixtures/enum-fhalf/main.thor")]
def ek_large : Files := [("main.thor",include_str "fixtures/enum-large/main.thor")]
def ek_cast32 : Files := [("main.thor",include_str "fixtures/enum-cast32/main.thor")]
def ek_durationrec : Files := [("main.thor",include_str "fixtures/enum-durationrec/main.thor")]

theorem enumWidths :
    Obligations ek_duration (printed ["1µs 4"]) ∧
    Obligations ek_bigname (printed ["true false"]) ∧
    Obligations ek_fhalf (printed ["0.5 1.5 2.5"]) ∧
    Obligations ek_large (printed ["55340232221128654851 -3 10.5"]) ∧
    Obligations ek_cast32 (printed ["special"]) ∧
    Obligations ek_durationrec (printed ["R{value = 2µs, flag = true}"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def ek_array : Files := [("main.thor",include_str "fixtures/enum-array/main.thor")]
def ek_aliasprint : Files := [("main.thor",include_str "fixtures/enum-aliasprint/main.thor")]
def ek_genericrec : Files := [("main.thor",include_str "fixtures/enum-genericrec/main.thor")]
def ek_mixed : Files := [("main.thor",include_str "fixtures/enum-mixed/main.thor")]

theorem enumContainers :
    Obligations ek_array (printed ["last ordinary"]) ∧
    Obligations ek_aliasprint (printed ["R{k = \"foo\", bad = %!(BAD ENUM VALUE=7)}"]) ∧
    Obligations ek_genericrec (printed ["last"]) ∧
    Obligations ek_mixed (printed ["Name{name = \"ok\", row = Record{side = 1, angle = 45, kind = \"last\"}}"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def ek_localenum : Files := [("main.thor",include_str "fixtures/enum-localenum/main.thor")]
def ek_localrec : Files := [("main.thor",include_str "fixtures/enum-localrec/main.thor")]
def ek_packageconstant : Files := [("main.thor",include_str "fixtures/enum-packageconstant/main.thor")]
def ek_typedconstant : Files := [("main.thor",include_str "fixtures/enum-typedconstant/main.thor")]

theorem enumScopes :
    Obligations ek_localenum (printed ["waiting"]) ∧
    Obligations ek_localrec (printed ["R{mode = \"last\", x = 4}"]) ∧
    Obligations ek_packageconstant (printed ["special true"]) ∧
    Obligations ek_typedconstant (printed ["special true"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

end Production.Standard.General.Reference.Surface.Tests
