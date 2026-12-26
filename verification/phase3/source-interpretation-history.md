# Archived source interpretation estimate

Frozen at 216/420. Use the [minimal specification tracker](source-progress.md) for current estimates. The previous criteria and recorded history follow.

The percentage estimates **work on the source interpretation**, including
the shared infrastructure. It gives no credit toward production
correspondence or the final theorem. Each named language family comes
from [the semantic review](semantic-review.md). Rows starting with + cover
work shared across families. Later compiler and vet report policies are
outside this estimate. Include the interpretation of their source inputs.

Weights of 1, 2 and 3 estimate small, medium and large increments of
integration work per level. Use only the highest consecutive level reached.

* 0 — Resolved rules or standalone readers only, no connection checked here.
* 1 — Derive relevant facts from raw source and check a distinguishing case.
* 2 — Consume the facts in the enclosing rules and check composition.
* 3 — Account for the entire row, including rejections and inherited behavior.
* 4 — Review the composed result at the ordinary command boundary. Show
  how the rule reaches the result without an extra premise for missing work.

A module in the evidence column is relative to `P3GeneralSource` and
names the checked definition or controls for the latest credit. Review
the evidence before changing a level. Reopen rows if new gaps appear.
A score of 100% still needs the [completion audit](../../docs/validation/translation-phase3.md#step-1--source-interpretation).

The report separates remaining points by level. Before an area reaches
a level, the time required for that level is entirely extrapolated.
As a sensitivity check the report doubles the cost per point for these
unsampled levels alone. A first sample removes that level from this
scenario. It takes more than one sample to establish a reliable pace.
Use the recent forecast errors below to decide how much weight to give
the estimate. Time includes review, investigating discrepancies and
waiting for checks during active work. Pauses between sessions do not
count toward it.

| Work | Weight | Level | Evidence | Scope |
| --- | ---: | ---: | --- | --- |
| +syntax | 3 | 2 | Input | Prepared files, tree construction, grammar and recovery |
| +packages | 2 | 2 | Protocol | Discovery, physical identities, active graph and order |
| +scope | 3 | 2 | Lookup | Local, package and imported names, including shadowing |
| +types | 3 | 2 | Types | Type expressions, representation, conversions and layouts |
| +bodies | 3 | 2 | Bodies | Body assembly, statement sequencing and lexical regions |
| +link | 2 | 2 | Graph | Close the executable call graph and select the entry |
| +lifecycle | 2 | 2 | StartupCases | Globals, package initialization and finalization |
| +interface | 2 | 2 | Interface | Public descriptions, observations and permitted contexts |
| +commands | 3 | 2 | Observation | Shared interpretation for build, run and vet with no fallback |
| +audit | 2 | 2 | AuditCases | Check interactions, inherited boundaries and missing inputs |
| requests | 2 | 2 | Selection | Effective reads, selection, imports and profiles |
| migration | 1 | 2 | ArrayBoundsCases | Reflected identities and per-file bounds |
| native | 3 | 2 | SDKCases | Inherited syntax, operators, ABI and native boundaries |
| arithmetic | 2 | 2 | InitialCases | Arithmetic, conversions and compound operands, including sequences and records |
| expressions | 2 | 2 | ExactCases | Exact numbers and their storage |
| selection | 2 | 2 | SwitchValueCases | Choices, intervals and switches |
| choice | 3 | 2 | ExecutionCases | Operand order, control transfers and defer |
| promotion | 1 | 2 | UsingCases | Promoted names and fields |
| iteration | 2 | 2 | IntervalCases | Typed iteration and conversions |
| optional | 2 | 2 | OptionalCases | Lazy alternatives and early exits |
| containers | 3 | 2 | GatherCommandCases | Comprehensions, sets and element ownership |
| slices | 3 | 2 | GrowthTraceCases | Indexing, views, generations and relocation |
| places | 3 | 2 | Assignment | Destinations, writes and aliases |
| bindings | 2 | 2 | Bindings | Local inference, immutability, implicit returns |
| specialization | 3 | 2 | SpecializedGroupCases | Generic bindings, overloads and constraints |
| callback | 3 | 2 | PortInstanceCases | Function signatures, values, capture and dispatch |
| inline-default | 2 | 2 | Defaults | Argument omission, override and default scope |
| result-query | 1 | 4 | QueryDecisionCases | Type-only probes without evaluating an operand |
| dependent-type | 2 | 4 | QueryDecisionCases | Dependent parameters and type defaults |
| application | 3 | 2 | RestCases | Activation, argument placement and results |
| ownership | 3 | 2 | BufferTraceCases | Inputs, escaping results and cleanup obligations |
| contracts | 3 | 2 | ContractRunCases | Enforced contracts at declaration and calls |
| container-contracts | 2 | 2 | ContainerCallCases | Transfers, draining and nested owners |
| shared-tickets | 2 | 2 | ShareCases | Shared access and ticket lifetime |
| concurrent-contracts | 2 | 2 | WorkCases | Worker rights and synchronization |
| format | 2 | 2 | InterpolationCases | Formatting and text ownership |
| format-library | 1 | 2 | FormatCases | Helper selection and effects |
| library-openings | 1 | 2 | ImportCases | Package openings and conflicts |
| slice-services | 2 | 2 | ServiceCases | Map, reduce and sort via source procedures |
| zip | 1 | 2 | ColumnCases | Zip lengths, permissions, row values and iteration |
| scoped-arenas | 1 | 2 | ArenaCases | Arena cleanup and exits |
| graph-copy | 2 | 2 | ObjectCases | Deep copies and identity |
| parallel-map | 2 | 2 | PMapCases | Worker calls and joined results |
| library | 1 | 2 | HashCases | Hash and helper behavior |
| staging | 3 | 2 | Refinement | Host jobs, execution and materialization |
| compile-choice | 2 | 2 | StaticValueCases | Selection under static conditions and modes |
| failures | 2 | 2 | ReviewCases | Failure location, priority and missing evidence |
| effects | 3 | 2 | ProviderCases | Allocation, declarations and ignored analysis |

## History

Record elapsed active seconds from the thread goal at each audited
milestone. Append a row after changing credits, and at least hourly during
long stretches of work even if no level changed. Use the same units across
checkpoints. If scope changes, record the score change due only to rescoring
in Adjustment so it earns no speed credit. Record regressions as lost work.
Compare any forecasts made for the last three intervals with the work
actually credited over the same time. Each prediction uses the previous
checkpoint's rate. After three intervals the ETA weights the recent
three-interval pace and long-term pace equally. After five intervals
the long-term pace uses only changes since the first measurement.
This removes the initial inventory from the speed estimate without
changing earlier predictions. If recent progress stops, withhold the ETA.
Update the [progress file](../../docs/validation/translation-progress.md#measuring-step-1)
with significant changes. The first pace assumes all initial credit took
the recorded time. Early shared work may progress faster than difficult
language families. Treat it as an extrapolation until several intervals
include both difficult and routine work.

| UTC | Active seconds | Earned | Total | Adjustment | Change |
| --- | ---: | ---: | ---: | ---: | --- |
| 2026-12-22 15:17 | 7032 | 90 | 420 | 0 | First baseline through direct-call defaults |
| 2026-12-22 15:30 | 7833 | 101 | 420 | 0 | Lifecycle, scalar interface and command observations from bytes |
| 2026-12-22 15:51 | 9129 | 107 | 420 | 0 | Native scalar host demands inside procedures, evaluated and used by the same checked bodies |
| 2026-12-22 16:08 | 10111 | 109 | 420 | 0 | Typed scalar arithmetic feeds declaration selection, dimensions, defaults and checks. No extra credit for overlapping staging work |
| 2026-12-22 16:17 | 10630 | 113 | 420 | 0 | Scalar switch statements compose with local control flow, deferred cleanup, helper selection and runtime |
| 2026-12-22 16:36 | 11811 | 113 | 420 | 0 | Runtime value switches and static expression selection. Both extend existing level 2 work. The remaining scope keeps both below level 3 |
| 2026-12-22 16:43 | 12255 | 113 | 420 | 0 | Local static branches share scope and cleanup. Staged selector and label calls now reach file constants in order. Static statement parsing at file scope remains open |
| 2026-12-22 16:56 | 13031 | 117 | 420 | 0 | Boolean result packs, lazy fallbacks, discard positions, early exits and panic sites compose with scalar commands |
| 2026-12-22 17:06 | 13591 | 121 | 420 | 0 | Scalar interval loops compose with fixed-width arithmetic, runtime bounds, deferred exits and staged calls. Collection indices remain open |
| 2026-12-22 17:28 | 14901 | 129 | 420 | 0 | Fixed-array indexing and per-file bounds reach build, run and vet. Storage and typed iteration compose with calls and staging. Views, resizing and reflection remain open |
| 2026-12-22 17:48 | 16157 | 132 | 420 | 0 | Borrowed slice origins and write requirements compose through calls, result slots and lexical storage. Full ownership, growth and rejection diagnostics remain open |
| 2026-12-22 18:01 | 16907 | 132 | 420 | 0 | Ordinary allocation, explicit and scoped release, overlapping copy and remembered owner rights now compose with direct calls. The ownership row still needs general exits and transfers |
| 2026-12-22 18:12 | 17537 | 132 | 420 | 0 | Dynamic integer arrays, capacity reuse, moving storage and cleanup now compose through ordinary calls. Corrected element access through immutable headers. Wider element layouts and complete diagnostics remain open |
| 2026-12-22 18:32 | 18794 | 136 | 420 | 0 | Result queries use ordinary call routing and declaration-site bindings. Installed, qualified, selected and wildcard openings reach enclosing requests. Generic selection and executable callback dispatch remain open |
| 2026-12-22 19:01 | 20482 | 146 | 420 | 0 | Inferred types, dependent result queries, explicit overrides and constraints compose with enclosing signatures and lexical uses. Executable instances and overloads remain open |
| 2026-12-22 19:32 | 22355 | 149 | 420 | 0 | Known callbacks and type choices enter checked generic bodies, recursive calls and instance-specific host jobs. Stored callbacks, overloads and public template interfaces remain open |
| 2026-12-22 19:51 | 23530 | 151 | 420 | 0 | Plain record fields, promoted paths, lexical openings and positional expansion share the same field identities. Pointer lifetimes, further layouts and complete rejection rules remain open |
| 2026-12-22 20:14 | 24898 | 151 | 420 | 0 | Integrated pointer access, promoted borrows, result origins and per-file feature permissions. Declaration-form using, additional member kinds and full ambiguity diagnostics block whole-rule credit |
| 2026-12-22 20:55 | 27362 | 151 | 420 | 0 | Declaration openings, original package exports, anonymous fields, coordinate aliases and collision diagnostics now share source rules. Rechecked 1,119 modules after the common parser changed. Enum and bit-field openings still need shared type support |
| 2026-12-22 21:17 | 28696 | 155 | 420 | 0 | Connected direct Integer and Rational values to contextual arithmetic, calls, ownership, host results and commands. Text construction, aggregate storage, literal budgets and full rejection coverage remain open |
| 2026-12-22 21:39 | 29999 | 155 | 420 | 0 | Reviewed package openings at the command boundary. Corrected qualifier choice, propagated definite import errors before host work and checked original slots. Mixed name precedence, per-name resolution under collisions and global execution remain open |
| 2026-12-22 22:01 | 31312 | 157 | 420 | 0 | Per-name lookup restores unrelated static conditions and refuses duplicate provider bindings. Zipped views compose with aliases, bounds, writes, iteration and projected return values. General descriptors and promoted rows remain open |
| 2026-12-22 22:15 | 32129 | 161 | 420 | 0 | One rule for source procedure dispatch covers checked generic headers, specialized calls and callbacks. Composed slice operations with ordinary bodies across packages and commands. SDK integration, variadic calls and allocator policies remain open |
| 2026-12-22 22:44 | 33872 | 165 | 420 | 0 | Shared variadic signatures and delivery cover queries, generic calls, callbacks and reductions. Formatted fields compose with expressions, temporary lifetimes, job execution and scoped owners. Helper selection, richer conversions and general stored callbacks remain open |
| 2026-12-22 23:17 | 35841 | 173 | 420 | 0 | Mixed Thor and Odin calls compose with default SDK output and library overrides. Allocating format helpers use a separate native interface premise. Read explicit contract clauses from active members. Native runtime discovery and checking body effects remain open |
| 2026-12-22 23:35 | 36954 | 176 | 420 | 0 | Derive body and caller ownership obligations from the same operands and lexical scopes as execution. Flat contracts compose across files and active instances including uncalled helpers. Containers, general callbacks and nested owners remain open |
| 2026-12-22 23:55 | 38173 | 180 | 420 | 0 | Connected explicit row transfers and drains to active declarations, direct callers and command diagnostics. Preserved inline capacity in types, inference and ownership checks. General nested execution, indirect transfers and aggregate paths remain open |
| 2026-12-23 00:23 | 39847 | 186 | 420 | 0 | Connected comprehension scopes, spreads and contents to iteration, checked borrowed set keys and ran integer comprehensions through ordinary commands. Key admissibility, reference storage, general constants and allocation failures remain open |
| 2026-12-23 00:44 | 41103 | 190 | 420 | 0 | Connected shared requests to typed ticket pools, aliases, guard rights, nested release and deferred calls. Exercised failure order and scalar graph replacement. General graph actions, native resolution and cross-procedure transport remain open |
| 2026-12-23 01:05 | 42341 | 194 | 420 | 0 | Connected resolved worker requests, disjoint intervals, ordinary callback execution, fallback, deferred waits and owner handoff. Physical field admission and the scheduler agree for supported slices. Aggregate scheduling, channels and command integration remain open |
| 2026-12-23 01:12 | 42758 | 196 | 420 | 0 | Connected basic.scoped_arena to saved and ambient allocators, explicit payment, lexical exits, deferred context, reset and failure. Checked integer-slice lifetimes and sibling independence. General operations, interprocedural allocator flow and escape checks remain open |
| 2026-12-23 01:28 | 43737 | 200 | 420 | 0 | Connected deepclone and deepfree to pointer arguments, recursive schemas, live graph traversal, shared destinations, interior views and allocator failures. Covered snapshot replacement. Maps, active variants, full allocator selection and general delivery remain open |
| 2026-12-23 01:37 | 44284 | 204 | 420 | 0 | Connected pmap to the selected procedure, written operands, positional field unpacking, result labels, allocation replies, interleaved callback execution, fallback and join. Generic and indirect targets, nondefault allocators and ordinary delivery remain open |
| 2026-12-23 01:44 | 44659 | 206 | 420 | 0 | Connected hash and try_hash to argument order, value layouts, logical content, active-path errors and explicit FNV64a. The two native algorithms retain exact input requests. Full layout and selector coverage, path formatting and native delivery remain open |
| 2026-12-23 01:52 | 45164 | 210 | 420 | 0 | Distinguished a completed request, a continuing job and a reachable missing rule. Proved agreement with ordinary calls when no earlier job intervenes. An admitted timed build still needs a rule. Full scope and command review remain open |
| 2026-12-23 02:13 | 46398 | 210 | 420 | 0 | Interpreted per-execution deadlines, recursive automatic jobs and the joint command result without a default. Missing source branches, explicit cycles and non-executable profiles remain open |
| 2026-12-23 02:54 | 48898 | 210 | 420 | 0 | Located read-only uses and concrete parameter errors. Separated the caller requirement from permissions inside a pure body. Restored file allocation policies and followed actual call paths to charged operations. General ownership, opaque effects and all full-scope reviews remain open |
| 2026-12-23 03:16 | 50194 | 210 | 420 | 0 | Separated mandatory conservative refusals from missing information. Extended allocation policy to release, inline values, result promotion, host materialization and annotated template storage, including use through a slice alias. No full-domain credit yet. |
| 2026-12-23 04:01 | 52913 | 210 | 420 | 0 | Reviewed formatting across calls, output streams, ownership and staging. Corrected empty string ownership and prevented forced and optional host execution of console calls. The installed helper boundary and SDK effect evidence still need source connections. |
| 2026-12-23 04:23 | 54251 | 210 | 420 | 0 | Bound ordinary calls to concrete SDK source and separated native execution from contract evidence. Checked flat Thor helpers, callers and discarded results. SDK aliases, inactive imports, full syntax and unsupported native refusals remain open. |
| 2026-12-23 04:46 | 55603 | 210 | 420 | 0 | Excluded misplaced imports before static branch selection. Derived initial package data and carried the same slots through calls, hooks and cleanup. Effectful initializers and full command observations remain open. |
| 2026-12-23 05:05 | 56733 | 210 | 420 | 0 | Reached the shared command observation for ordered package initialization, including callees, live slots, optional and mandatory host work and mixed runtime reads. Checked negative oracles and local build-mode differences. General declaration errors, cycles and storage shapes still need review. |
| 2026-12-23 05:32 | 58385 | 210 | 420 | 0 | Separated direct declaration cycles from indirect zero reads and distinguished retained calls from staged calls. Added group scheduling and static arm selection, fixed global string lifetime and checked all six byte comparisons. General diagnostic coverage and other storage forms remain open. |
| 2026-12-23 05:56 | 59821 | 210 | 420 | 0 | Shared overload selection between calls and type queries for concrete scalar groups. Added query shape, location and result proofs and tested two deliberately incorrect rules. Group arguments in callback positions, generic candidates and inherited comparisons still need work. |
| 2026-12-23 06:20 | 61218 | 210 | 420 | 0 | Shared signature selection for groups in callback positions, checked receiver contexts, one-way purity and erased constant callbacks. Corrected runtime versus compile-time callback selection. Stored callbacks and full error coverage remain open. |
| 2026-12-23 06:47 | 62844 | 210 | 420 | 0 | Connected local callback slots, choices, nil, returns and reassignment to the ordinary command interpretation. Repaired unsupported result selection and distinguished a possible callback effect from a diagnostic witness. Provider flow, general signatures and captures remain open. |
| 2026-12-23 07:11 | 64290 | 210 | 420 | 0 | Followed callback values through copies, joins, exits and delayed execution. Checked explicit read-only slice ports on assignments and calls, including reordered arguments and returned views. Recorded named argument and deferred allocation discrepancies in the Mac compiler. General signatures, transfers and diagnostics remain open. |
| 2026-12-23 07:27 | 65254 | 210 | 420 | 0 | Compared callback permissions at each value transfer. Located missing guarantees across copies, calls, named returns and packed results. Confirmed a compiler discrepancy in multi-result assignment. Type-only contexts, computed providers and general signatures remain open. |
| 2026-12-23 07:45 | 66326 | 210 | 420 | 0 | Reused expression placement for queries in local variable types. Preserved static references and callback obligations while proving erasure at scope and routine boundaries. Checked 29 Mac cases and recorded a misleading label diagnostic. Aliases and signatures still need the shared treatment. |
| 2026-12-23 08:09 | 67815 | 210 | 420 | 0 | Bound concrete signature fields in order and aliases at block entry. Carried type-only callback obligations into header and local checks. Two negative changes broke 40 and 15 controls respectively. Compared 21 Mac cases, recording two disagreements and one unresolved diagnosis. Generic and higher-order scope remains partial. |
| 2026-12-23 08:31 | 69120 | 210 | 420 | 0 | Required a checked specialized body in type queries, including aliases, named results, erased operands and default expressions. Kept activation separate and rechecked independent declaration obligations on overrides. Direct generic read-only ports and broader selection still need work. |
| 2026-12-23 08:57 | 70695 | 210 | 420 | 0 | Unified permission checks on generic and grouped callbacks, including static queries and forwarded parameters. Checked 86 new source controls. Recorded compiler differences for group members and nested return queries. General overload ranking, nested interfaces and coverage beyond these cases remain open. |
| 2026-12-23 09:20 | 72042 | 210 | 420 | 0 | Compared typed overloads in calls and queries including structural, nominal and procedure arguments. Added 57 controls. Four rule changes failed 3, 2, 3 and 7 controls. Recorded four compiler discrepancies and two preliminary variadic examples. General ranking and coverage remain open. |
| 2026-12-23 09:50 | 73874 | 210 | 420 | 0 | Shared fixed, variadic and inferred template selection across calls and queries. Added symbolic headers for dormant procedures and scalar conversions. Net 185 more source controls. Ten deliberate changes detected. General patterns, erased ports and inherited rest inference remain open. |
| 2026-12-23 10:20 | 75673 | 210 | 420 | 0 | Separated incompatible type patterns from unknown evidence and shared erased input placement across selection and activation. Required type arguments are positional. Queries on addresses require writable storage. Added 83 net source controls. Seven deliberate changes detected. Specialized patterns, value parameters and runtime typeid remain open. |
| 2026-12-23 10:53 | 77647 | 210 | 420 | 0 | Specialized types now retain outer identities and project nested bindings. Shared constraints, ranking and identifier diagnostics cover typed and untyped operands, including live predicates. Added 130 net source controls. Ten deliberate changes were detected during development. Scalar value parameters, mixed callback groups, general conversions and full syntax coverage remain open. |
| 2026-12-23 11:15 | 78966 | 210 | 420 | 0 | Scalar value arguments now participate in signature formation, ranking, identity and body checking. Added 174 controls. Six deliberately incorrect changes were detected. A nested job awaiting staging cannot force the runtime overload. Inline jobs affecting selection, symbolic extents and general conversions remain open. |
| 2026-12-23 11:43 | 80609 | 210 | 420 | 0 | Staged operand selection now uses completed child results and preserves static uses. Indexed callback queries check the declared interface, bounds and permissions without invoking operands. Added 106 source controls and detected seven deliberate changes. Sharing staged work across the ordinary command and two observed model disagreements remain open. |
| 2026-12-23 12:10 | 82236 | 210 | 420 | 0 | Staged scalar selection now uses earlier jobs and guards through build, run and vet. The formal judgment allows any finite number of resumptions per request and proves that determined answers persist. Six previously open cases now succeed. Added 72 source controls. Six deliberate changes detected. Type-only query scope and pending selections in initializers remain open. |
| 2026-12-23 12:39 | 83984 | 210 | 420 | 0 | Result queries now keep type-only directives out of the written job list, preserve ordered fields through storage, and expose multi-output callback aliases in the command interface. Added 87 controls and detected six deliberate changes. Computed callees and value-dependent queries still need work. |
| 2026-12-23 13:31 | 87125 | 210 | 420 | 0 | Anonymous procedure bodies, callback table parameter interfaces and explicit empty packs now compose with typed calls. Added 189 source controls. The query rule still needs a complete accounting of call outcomes. The separate compiler discrepancy earns no credit. |
| 2026-12-23 14:12 | 89562 | 216 | 420 | 0 | Reviewed result queries and dependent type slots through build, run and vet. Covered all query outcomes, declaration prefixes, explicit and omitted choices, later field lookup and errors. Replayed 95 additional controls. The README first body still needs native packing. Two of 48 areas reached level 4 in this first review interval. |
