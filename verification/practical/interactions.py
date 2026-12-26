"""Reviewed joint exercises. A link means the test checks this combination.
An area is a priority from the definition audit, never a proof of its full join.
"""
from dataclasses import dataclass


@dataclass(frozen=True)
class Exercise:
    label: str
    test: str
    rules: str
    context: str
    area: str
    sample: str = ''  # Nonempty only for bounded generators with a stated domain.


def case(label, test, rules, context, area, sample=''):
    return Exercise(label, 'tests.test_' + test, rules, context, area, sample)


ORDER = 'evaluation_order.EvaluationOrderTests.test_'
ALIAS = 'fn_safety_generated.GeneratedFnSafetyTests.test_'
OWNER = 'fn_owner_transfers.NamedTransferProofTests.test_'
EXIT = 'deferred_exits.DeferredExitTests.test_'
WORK = 'worker_composition.WorkerComposition.test_'
PROJECT = 'project_contract_composition.Composition.test_'
PROD = 'translation_production.Production.test_'
CACHE = 'rust_disk_cache.RustDiskCacheTests.test_'
G = 'project / helper'
S = 'project / storage'
H = 'project / host'
P = 'project / permissions'
W = 'worker / shared state'
A = 'scalar / project'
T = 'source / target'
SHAPES = '48 ordered shape pairs × 9 inputs'
CALLS = '3 alias paths × 4 calls × 2 cleanups'
EXPRESSIONS = ('eval-order eval-choice switch-result switch-compare expr-ternary expr-array '
               'index-sequence collection-build format-fields format-life')

CASES = (
    case('Inline runtime traces', ORDER+'nested_runtime_expressions', EXPRESSIONS, 'syntax/format', G, SHAPES),
    case('Host traces with pure callbacks', ORDER+'compile_time_expressions_return_their_traces',
         EXPRESSIONS+' phase-run fn-callback', 'syntax/call', H, SHAPES),
    case('Discarded switch slots', ORDER+'multi_result_discard_masks_and_lazy_switch',
         'eval-order switch-result switch-skip optional-list', 'syntax/results', G),
    case('Typed and array iteration', ORDER+'array_sources_match_native_iteration',
         'eval-order loop-typed collection-build', 'syntax/iteration', G),
    case('Computed tuple callbacks', ORDER+'computed_tuple_callbacks_in_switch_format_and_optional_paths',
         'eval-order switch-result format-fields optional-panic', 'syntax/optional', G),
    case('Dead argument diagnostics', ALIAS+'each_released_argument_is_reported_at_its_call',
         'fn-input fn-callback storage-access tool-errors', 'module/pure', S, CALLS),
    case('Live aliases and callbacks', ALIAS+'live_alias_callback_cleanup_combinations',
         'fn-input fn-callback storage-clean eval-defer', 'module/pure', S, CALLS),
    case('Checked callback reads', ALIAS+'checked_fn_callers_and_callbacks_that_read_the_view',
         'fn-input fn-callback storage-access eval-defer', 'module/pure', S, CALLS+' × live/dead'),
    case('Aliases in #run', ALIAS+'compile_time_alias_callback_and_cleanup_combinations',
         'phase-run fn-input fn-callback eval-defer', 'module/pure', H, '2 holders × 2 cleanups'),
    case('Branch-sensitive reads', 'fn_safety_branches.BranchAliasTests.test_bounded_alias_reads_after_if',
         'storage-access eval-defer fn-input storage-clean', 'syntax/scope', S,
         '8,675 paths × 2 aliases × 3 read sites'),
    case('Relocated views', 'fn_safety_branches.BranchAliasTests.test_relocation_after_join_invalidates_earlier_views',
         'storage-generation storage-access', 'effect/generation', S),
    case('Returned owners', OWNER+'branch_cleanup_and_return_oracle',
         'fn-result fn-named storage-clean eval-exit eval-defer', 'effect/named', S, '256 exit/cleanup cases'),
    case('Slot replacement', OWNER+'element_release_and_transfer_oracle',
         'fn-result fn-named storage-clean', 'effect/named', S, '488 ownership cases'),
    case('Whole arrays', OWNER+'whole_array_transfer_oracle',
         'fn-result fn-named storage-clean', 'effect/named', S, '390 array cases'),
    case('Deferred transfers', EXIT+'bounded_static_exits',
         'eval-exit eval-defer fn-result storage-clean optional-return', 'syntax/scope', S, '468 static exits'),
    case('Early propagation', EXIT+'or_return_in_initializers_assignments_and_statements',
         'optional-return eval-choice eval-exit', 'effect/propagation', S),
    case('Result after cleanup', EXIT+'runtime_and_run_match_cleanup_trace_and_returned_allocation',
         'eval-defer eval-exit phase-run storage-clean', 'syntax/scope', H),
    case('Early formatted return', 'fn_named_owners.FnNamedOwnerTests.test_complete_branch_release_or_transfer_matrix',
         'fn-named fn-result format-life storage-clean', 'effect/named', S, '4 arm pairs × 2 exits'),
    case('Conditional transfer', 'project_ownership_transfers.OwnershipTransfers.test_two_outcome_cleanup_matrix',
         'contract-guard contract-take contract-owns storage-clean', 'effect/guard', P, '36 outcome/alias cases'),
    case('Generic callback loans', PROJECT+'callback_generic_specializations_and_aliases',
         'contract-check contract-return-view storage-access', 'syntax/attributes', P),
    case('Worker overlap', WORK+'interval_matrix', 'contract-worker storage-access', 'effect/worker', W,
         '100 interval pairs'),
    case('Outstanding jobs', WORK+'queue_prefixes', 'contract-worker storage-clean', 'effect/worker', W,
         '60 operation prefixes'),
    case('Shared tickets', PROJECT+'ticket_aliases_and_failed_acquisition_obligations',
         'contract-shared storage-clean', 'effect/ticket', W),
    case('Host value reconstruction', 'extension_contracts.ExtensionContracts.test_required_execution_replays_independent_owned_values',
         'phase-run phase-cache fn-result', 'syntax/run', H),
    case('Scalar composition', 'translation_composition.Composition.test_generated_compositions',
         'fn-tail phase-run phase-policy', 'render/fold', A, '4 outer/mode pairs × 4 inner forms'),
    case('Cache eviction', CACHE+'eviction_rebuilds_identical_checked_and_unchecked_programs',
         'phase-cache phase-run', 'policy/cache', A),
    case('Concurrent builds', CACHE+'concurrent_builds_share_cache_and_produce_complete_programs',
         'phase-cache phase-run', 'syntax/run', A),
    case('Interrupted build', CACHE+'killing_a_cold_build_allows_the_next_build_to_warm_the_cache',
         'phase-cache phase-run', 'syntax/run', A),
    case('Nested destinations', 'translation_evaluation.Evaluation.test_bounded_aliases',
         'eval-order index-sequence index-view storage-access', 'syntax/location', T,
         'indices, aliases, offsets and bounds policies'),
    case('Typed delivery', PROD+'typed_changes_and_events',
         'binding-immutable scope-owner phase-run index-sequence', 'syntax/storage', T),
    case('Stale typed output', PROD+'cold_hit_and_changed_input',
         'phase-cache phase-run emit-certificate', 'syntax/run', T),
    case('Runtime signatures', 'translation_certificate.Certificate.test_runtime_packages',
         'emit-certificate basic-import basic-pmap', 'fragment/witness', T),
    case('Edits across defines', 'extension_contracts.ExtensionContracts.test_immutable_apply_preserves_both_configurations',
         'vet-edit binding-immutable program-selection', 'effect/editing', P),
    case('Ignored declarations', 'vet_ignore_sets.VetIgnoreSetTests.test_apply_keeps_ignored_declarations_and_applies_other_corrections',
         'attr-ignore vet-edit', 'syntax/attributes', P),
    case('Caller expressions and locations', 'parameter_contracts.ParameterContractTests.test_automatic_metadata_direct_aliases_and_callbacks',
         'call-site names-location', 'syntax/arguments', T),
    case('Inactive constant arms', 'switch_results.SwitchResultTests.test_compile_switch_multi_constants_visibility_and_unchecked_arms',
         'phase-switch names-scope', 'syntax/static-switch', H),
    case('Query in a dependent default', 'pmap.ParallelMapTests.test_query_defaults_work_in_ordinary_library_functions',
         'call-type call-query names-import', 'syntax/poly', G),
    case('Discarded large values', 'big_language.BigLanguageTests.test_anonymous_arguments_getters_and_discarded_results_are_released',
         'number-big storage-clean', 'module/big', S),
    case('Custom formatter calls', 'formatting.FormattingTests.test_custom_formatter_registry_and_expanded_source_forms',
         'format-helpers format-fields format-life', 'syntax/format', G),
    case('Graph storage in native library', 'deepclone.DeepcloneTests.test_native_graph_suite_checked_and_unchecked',
         'basic-clone storage-access', 'basic/graph', S),
    case('Imported callback defaults', 'defaults.DefaultCallbackTests.test_imported_defaults_selected_aliases_native_callers_and_multiple_callbacks',
         'call-default names-import program-odin', 'syntax/arguments', G),
    case('Cycles and shared backing', 'hash.HashTests.test_cycle_shared_storage_and_pointer_identity_contract',
         'basic-hash storage-access', 'basic/hash', S),
    case('Migrated slice bounds', 'extension_contracts.OdinCompatibilityContract.test_migrated_native_sequence_bounds',
         'program-migration program-odin emit-policy', 'policy/language', T),
    case('Assignment targets before operands', 'native_policy_projection.NativePolicyProjectionTests.test_generic_multiple_assignment_captures_all_targets_before_rhs',
         'emit-assignment eval-order', 'role/write', T),
    case('Promotion after edits', 'using_default.UsingDefaultTests.test_edits_add_and_remove_the_automatic_feature_without_stale_cache',
         'names-using phase-cache', 'options/feature', A),
    case('Query skips execution', ORDER+'result_type_queries_validate_computed_calls_without_running_them',
         'call-query eval-order', 'syntax/call', G),
    case('Saved arena parent', 'scoped_arena.ScopedArenaTests.test_cleanup_frees_blocks_and_management_using_saved_parent',
         'basic-arena storage-clean eval-defer', 'basic/arena', S),
    case('Generic mapped results', 'basic_extensions.BasicExtensionTests.test_data_first_callbacks_infer_polymorphic_specializations',
         'basic-map storage-clean eval-defer', 'basic/transform', G),
    case('Replacing a comparator', 'defaults.DefaultCallbackTests.test_sorted_defaults_multiple_types_and_custom_comparators',
         'basic-sort call-default', 'basic/sort', G),
    case('Specialized callback sets', 'fn_composition.Composition.test_guide',
         'fn-specialize fn-callback', 'render/checked-call', P),
    case('Zip imports and aliasing', 'basic.BasicTests.test_zip_alias_imports_iteration_lengths_and_shared_columns',
         'basic-zip basic-import storage-access', 'basic/zip', S),
)


def catalogue(audit, selected):
    out = {}
    for ex in CASES:
        keys = ex.rules.split()
        if (ex.label in out or ex.test not in selected or len(set(keys)) != len(keys)
                or len(keys) < 2 or not set(keys) <= audit['rules'].keys()
                or ex.area not in audit['combinations']
                or not set(keys).intersection(audit['contexts'][ex.context]['projections'])):
            raise ValueError('unresolved interaction '+ex.label)
        out[ex.label] = dict(test=ex.test, rules=keys, context=ex.context, area=ex.area, sample=ex.sample)
    return out
