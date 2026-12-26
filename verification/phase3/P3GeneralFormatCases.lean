import P3GeneralReplayChecks
import P3GeneralPackCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 190000000


def fh_spec : Files := [("main.thor",include_str "fixtures/format-api-spec/main.thor")]
def fh_int : Files := [("main.thor",include_str "fixtures/format-api-int/main.thor")]
def fh_blank : Files := [("main.thor",include_str "fixtures/format-api-blank/main.thor")]
def fh_implicit : Files := [("main.thor",include_str "fixtures/format-api-implicit/main.thor")]
def fh_alias : Files := [("main.thor",include_str "fixtures/format-api-alias/main.thor")]
def fh_first : Files := [("main.thor",include_str "fixtures/format-api-first/main.thor")]
def fh_last : Files := [("main.thor",include_str "fixtures/format-api-last/main.thor")]
def fh_const : Files := [("main.thor",include_str "fixtures/format-api-const/main.thor")]
def fh_group : Files := [("main.thor",include_str "fixtures/format-api-group/main.thor")]
def fh_quote : Files := [("main.thor",include_str "fixtures/format-api-quote/main.thor")]
def fh_recycle : Files := [("main.thor",include_str "fixtures/format-api-recycle/main.thor")]
def fh_conditional : Files := [("main.thor",include_str "fixtures/format-api-conditional/main.thor")]
def fh_escaped : Files := [("main.thor",include_str "fixtures/format-api-escaped/main.thor")]
def fh_inner : Files := [("main.thor",include_str "fixtures/format-api-inner/main.thor")]
def fh_ret : Files := [("main.thor",include_str "fixtures/format-api-ret/main.thor")]
def fh_scoped : Files := [("main.thor",include_str "fixtures/format-api-scoped/main.thor")]
def fh_word : Files := [("main.thor",include_str "fixtures/format-api-word/main.thor")]
def fh_hex : Files := [("main.thor",include_str "fixtures/format-api-hex/main.thor")]
def fh_builtin : Files := [("main.thor",include_str "fixtures/format-api-builtin/main.thor")]
def fh_nested : Files := [("main.thor",include_str "fixtures/format-api-nested/main.thor")]
def fh_shadow : Files := [("main.thor",include_str "fixtures/format-api-shadow/main.thor")]
def fh_library : Files := [("main.thor",include_str "fixtures/library/main.thor")]
def fh_selections : Files := [("main.thor",include_str "fixtures/selections/main.thor")]

theorem formatPresentation :
    Obligations fh_spec (printed ["0x00002a"]) ∧
    Obligations fh_hex (printed [" 0x0002A"]) ∧
    Obligations fh_word (printed ["12,345"]) := by
  refine ⟨fromFiles (n := 1400) ?_ ?_ ?_,
    fromFiles (n := 1400) ?_ ?_ ?_,
    fromFiles (n := 1400) ?_ ?_ ?_⟩ <;> decide +kernel

theorem formatBindings :
    Obligations fh_const (printed ["____-1,234"]) ∧
    Obligations fh_int (printed ["■42■■"]) ∧
    Obligations fh_implicit (printed ["40"]) := by
  refine ⟨fromFiles (n := 1400) ?_ ?_ ?_,
    fromFiles (n := 1400) ?_ ?_ ?_,
    fromFiles (n := 1400) ?_ ?_ ?_⟩ <;> decide +kernel

theorem formatSelected :
    Obligations fh_group (printed ["3,456,789"]) ∧
    Obligations fh_shadow (printed ["15"]) ∧
    Obligations fh_escaped (printed ["+++12"]) := by
  refine ⟨fromFiles (n := 1400) ?_ ?_ ?_,
    fromFiles (n := 1400) ?_ ?_ ?_,
    fromFiles (n := 1400) ?_ ?_ ?_⟩ <;> decide +kernel

theorem formatStrings :
    Obligations fh_quote (printed ["  Aλ"]) ∧
    Obligations fh_blank (printed [""]) ∧
    Obligations fh_conditional (printed ["__true"]) := by
  refine ⟨fromFiles (n := 1400) ?_ ?_ ?_,
    fromFiles (n := 1400) ?_ ?_ ?_,
    fromFiles (n := 1400) ?_ ?_ ?_⟩ <;> decide +kernel

theorem formatOperandEffects :
    Obligations fh_first (printed ["5","123","..123"]) ∧
    Obligations fh_last (printed ["123","5","123.."]) ∧
    Obligations fh_builtin (printed ["2,300"]) := by
  refine ⟨fromFiles (n := 1400) ?_ ?_ ?_,
    fromFiles (n := 1400) ?_ ?_ ?_,
    fromFiles (n := 1400) ?_ ?_ ?_⟩ <;> decide +kernel

theorem formatInnerEffects :
    Obligations fh_nested (printed ["5","123","<..1>"]) ∧
    Obligations fh_inner (printed ["6","123","   123"]) ∧
    Obligations fh_alias (printed ["   12"]) := by
  refine ⟨fromFiles (n := 1400) ?_ ?_ ?_,
    fromFiles (n := 1400) ?_ ?_ ?_,
    fromFiles (n := 1400) ?_ ?_ ?_⟩ <;> decide +kernel

theorem formatOwnerTransfer :
    Obligations fh_ret (printed ["-2,345"]) ∧
    Obligations fh_recycle (printed ["10,001"]) ∧
    Obligations fh_scoped (printed ["  1","3"]) := by
  refine ⟨fromFiles (n := 1400) ?_ ?_ ?_,
    fromFiles (n := 1400) ?_ ?_ ?_,
    fromFiles (n := 1400) ?_ ?_ ?_⟩ <;> decide +kernel

theorem formatEarlierSources :
    Obligations fh_library (printed ["1,234,567","6","42","    42","-17","7","-17____","..34,055...","true","length=9"]) ∧
    Obligations fh_selections (printed ["-123,456","界界界label","90,210"]) := by
  refine ⟨fromFiles (n := 3000) ?_ ?_ ?_,
    fromFiles (n := 1400) ?_ ?_ ?_⟩ <;> decide +kernel

theorem formatEarlierAgreement :
    Compare.same (Compare.priorReplay fh_library) (Compare.fresh fh_library) ∧
    Compare.same (Compare.priorReplay fh_selections) (Compare.fresh fh_selections) := by
  decide +kernel

end Production.Standard.General.Reference.Surface.Tests
