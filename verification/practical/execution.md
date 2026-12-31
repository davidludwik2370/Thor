# Differential execution of cross-feature programs

[Hardening roadmap](../phase3/hardening-roadmap.md) · [Seed grammar and contracts](compositions.md) · [Runner](execution_compare.py) · [Tests](../../tests/test_execution_compare.py)

Stage 3 checks whether the same source-level choices give the same observable
results through different translation and execution paths. A release runs
the fixed window after Stage 2 on the same serial lane. No old report can
replace a fresh execution. Ordinary builds have no additional work.

## What is compared

Each seed defines one program with two independent Boolean inputs. A **route**
is a pair of inputs in the order `false,false`, `false,true`, `true,false`,
`true,true`. Every execution must match the Python model's value, signed
transfer result and complete ordered effect trace. The observer records
operand evaluations, branch effects and deferred notes. A tracking allocator
checks the observed calls for outstanding allocations and bad frees even
when assertions are disabled. The separate fold columns are value checks.
There is no complete trace of individual allocations.

| Path | Seeds | Forms | Profiles | Histories | Route observations |
| --- | ---: | ---: | ---: | ---: | ---: |
| Independent Odin | 160 | 1 | 2 | 1 | 1,280 |
| Standalone emitted Odin | 160 | 1 | 2 | 2 | 2,560 |
| Thor run with runtime and staged columns | 10 | 8 | 4 | 2 | 2,560 |

This gives 6,400 observations of 640 distinct input routes. The original
[Stage 2 build checks](compositions.md) remain separate. Repetitions and
rewrites establish agreement on the same inputs.

* The [Odin reference](execution_sources.py) consumes the typed tree without
  using Thor rendering or predicted outputs. It reads elements directly,
  uses ordinary branches and sequenced temporaries, and reduces the owner's
  contents to an integer before leaving the producer. The accepted transfer
  preserves the sign and the declined transfer reverses it. Repeated result
  occurrences must act as independent promoted owners. The second result's
  increment contributes to the digest without changing the first.
* All 160 configurations run through both the reference and `thor transpile`
  with normal compile-time policy in batches of 16, checked and optimized
  (`-o:speed`). Standalone Odin must compile the emitted bytes on the first
  try with the chosen profile and the required collection paths. No source
  changes or retries are allowed. The root Odin file must be byte-identical
  on the warm invocation at the same path. Separate project directories can
  change embedded source paths, private helper names and declaration order.
* Two opposite corners per result layout exercise every combination of
  polymorphic or explicit integer signatures, callback or direct reads and
  arithmetic, and original or rewritten control flow. The rewrite swaps
  `if` and `switch`, bare and explicit returns, guard polarity and condition
  order, reversing the caller arms. It preserves the aliases. The model
  checks the rewrite before execution. A direct call evaluates the two
  arithmetic operands exactly once before selecting the operation.
* The eight forms each run with `thor run --comptime=required` under both
  profiles above, plus `-disable-assert` alone and optimized unchecked
  (`-o:speed -disable-assert -no-bounds-check -no-type-assert`). Each line
  includes an explicit `#runtime` result before the `#run` result. Both must
  match the original model. Odin can still optimize runtime expressions.
  Only generated programs with defined behavior are used for these runs.

A cold Thor invocation starts with a new temporary compiler cache. The warm
invocation uses that populated cache after removing the previous output
directory and test executable. This tests the observable effect of a warm
cache, without requiring a particular cache hit. The whole temporary
workspace is then removed. Reference-only Odin builds have no Thor cache.

## Diagnostics and edits

The [editor comparison](execution_editor.py) uses a real TLS process per
corner seed. The CLI checks a separate on-disk source. TLS receives those
same bytes through open and change notifications while its saved source
stays unchanged. Each invalid program is checked only. There is no entry
call to the invalid code and no executable is run.

An independent source anchor specifies the offending token or statement
and the relevant earlier cleanup, allocation, transfer or exit. The checks
include Unicode before the problem, both LF and CRLF, UTF-8 byte offsets
and UTF-16 editor ranges. Both tools must report the same messages,
severities, codes, full ranges and related information at the right file.
The 92 invalid edits must yield 94 errors, including both distinct result
slots on each of two shared return statements. Each final valid edit adds
one intentional unused declaration. Its unique warning confirms that the
compiler checked the repaired buffer and all older errors disappeared.
A preliminary empty parser notification cannot satisfy this check.

The regression suite also compiles three intentionally different, well-defined
programs. An extra Odin event, a changed peer increment in the staged path
and an incorrect runtime column must each fail at the first mismatched row.
A build failure does not count as detecting the difference.

## Run, replay and investigate

Use the same checkout, compiler, Odin and TLS for report replay.

```sh
python3 tools/build_compiler.py
python3 tools/build_tls.py
mkdir -p dist/validation
D=$(mktemp -d "$PWD/dist/validation/execution.XXXXXXXX")
python3 -m verification.practical.execution_compare run "$D/execution.json"
python3 -m verification.practical.execution_compare check "$D/execution.json"
python3 -m verification.practical.execution_compare show 128/odin/checked
python3 -m verification.practical.execution_compare show 128/transpile/release
python3 -m verification.practical.execution_compare show int-direct-rewrite/unchecked
python3 -m verification.practical.execution_compare show edit/159/released-result
```

Use `--start 20261230` with `run` and `show` for the second review window.
The numeric execution label is the first seed in a batch. Within a batch,
row `i` belongs to `seeds[i // 4]` and route `i % 4`, starting at zero.
For individual expectations use `python3 -m verification.practical.composition_run show SEED --model`.

The report retains input digests, profile and policy, tool binary hashes,
observed lines, exit status, independent and emitted Odin digests and both
diagnostic records. A saved check regenerates the schedule and predictions
and checks agreement, including the pair of emitted hashes. It does not
recompile, reconstruct the original emitted bytes or authenticate the
report. This is bounded evidence for the sampled programs, distinct from
a proof of all translations or memory safety.
