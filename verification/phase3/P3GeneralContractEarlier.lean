import P3GeneralReplayChecks
import P3GeneralPackCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 190000000


def ct_contracts : Files := [("main.thor",include_str "fixtures/contracts/main.thor")]
def ct_contract_relay : Files := [("main.thor",include_str "fixtures/contract_relay/main.thor")]
def ct_contract_choice : Files := [("main.thor",include_str "fixtures/contract_choice/main.thor")]
def ct_contract_relay_choice : Files := [("main.thor",include_str "fixtures/contract_relay_choice/main.thor")]
def ct_contract_guard : Files := [("main.thor",include_str "fixtures/contract_guard/main.thor")]
def ct_contract_relay_guard : Files := [("main.thor",include_str "fixtures/contract_relay_guard/main.thor")]

theorem contractOriginals :
    Obligations ct_contracts (printed ["42"]) ∧
    Obligations ct_contract_relay (printed ["42"]) := by
  refine ⟨fromFiles (n := 1600) ?_ ?_ ?_,
    fromFiles (n := 1600) ?_ ?_ ?_⟩ <;> decide +kernel

theorem contractSelectors :
    Obligations ct_contract_choice (printed ["0","1"]) ∧
    Obligations ct_contract_relay_choice (printed ["0","1"]) := by
  refine ⟨fromFiles (n := 1600) ?_ ?_ ?_,
    fromFiles (n := 1600) ?_ ?_ ?_⟩ <;> decide +kernel

theorem contractOriginalFlags :
    Obligations ct_contract_guard (printed ["3"]) ∧
    Obligations ct_contract_relay_guard (printed ["3"]) := by
  refine ⟨fromFiles (n := 1600) ?_ ?_ ?_,
    fromFiles (n := 1600) ?_ ?_ ?_⟩ <;> decide +kernel

theorem contractEarlierAgreement :
    Compare.same (Compare.priorReplay ct_contracts) (Compare.fresh ct_contracts) ∧
    Compare.same (Compare.priorReplay ct_contract_relay) (Compare.fresh ct_contract_relay) ∧
    Compare.same (Compare.priorReplay ct_contract_choice) (Compare.fresh ct_contract_choice) ∧
    Compare.same (Compare.priorReplay ct_contract_relay_choice) (Compare.fresh ct_contract_relay_choice) ∧
    Compare.same (Compare.priorReplay ct_contract_guard) (Compare.fresh ct_contract_guard) ∧
    Compare.same (Compare.priorReplay ct_contract_relay_guard) (Compare.fresh ct_contract_relay_guard) := by
  decide +kernel

end Production.Standard.General.Reference.Surface.Tests
