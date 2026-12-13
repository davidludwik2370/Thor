# What a checked function certificate proves

A certificate answers a specific question. Assuming valid slice inputs and checked bounds, can **any** modeled execution read or write outside live storage, write through a borrowed input, release somebody else's storage, or return with an outstanding local owner?

The [checker](../../tools/check_vet_source.py) can answer this for a small fragment. Ordinary builds and vet run without Lean. An ordinary `safe` verdict or a successful build alone carries no per-function Lean certificate.

## Try it

Save the following as `main.thor` in a temporary directory.

```thor
package main

choose_copy :: fn(a, b: []int) -> []int {
    temp ~:= make([]int, 1)
    temp[0] = a[0]
    result := make([]int, 1)
    if temp[0] > 0 {
        result[0] = b[0]
        return result
    }
    result[0] = temp[0]
    return result
}

main :: proc() {}
```

From a built checkout with Lean 4 on PATH, run the following commands with the path to your file. Use an unused filename for the output.

```sh
python3 tools/check_vet_source.py /path/to/main.thor --fn choose_copy --certificate Replay.lean
python3 tools/check_vet_source.py /path/to/main.thor --fn choose_copy --verify Replay.lean
```

Both arguments can denote the same array or overlap. A short input can cause a checked trap. On either normal return, the temporary is released, the result is a fresh whole allocation, and the caller retains its original storage. The result contents and termination are separate questions.

## Calls, concrete types and callback choices

For a second example, use this as the entire file.

```thor
package main

first :: fn(xs: []$T) -> T { xs[0] }
second :: fn(xs: []int) -> int { xs[1] }
apply :: fn(xs: []$T, cb: fn([]T) -> T) -> T { cb(xs) }
relay :: fn(xs: []int) -> int { apply(xs, second) }

main :: proc() {
    a := []int{1, 2}
    _ = first(a)
    _ = relay(a)
}
```

```sh
python3 tools/check_vet_source.py /path/to/main.thor --fn relay
python3 tools/check_vet_source.py /path/to/main.thor --fn apply --type T=int \
    --callback cb=first --callback cb=second --certificate Apply.lean
```

The first command follows the direct call, infers `T=int` and checks `second`. The second proves a conditional statement about `apply`. It holds for every valid integer slice if `cb` is either `first[int]` or `second`. **The caller must meet that condition.** Listing two alternatives checks both, even if only one is used in `main`. The call to `first(a)` gives Thor an actual checked integer specialization. An unrelated byte specialization would not suffice. To replay the second proof, replace `--certificate` with `--verify` and keep the same bindings.

The tool copies the source bytes into an isolated directory. It matches the SHA-256 of the file and checks every reachable function's name, byte span and concrete type bindings against Rust's checked instances. The [source adapter](../../tools/fn_certificate.py) follows immutable aliases and both arms of each branch up to the first return. It records scopes and registration points so Lean can schedule cleanup. Repeated calls reuse a proof only with the same specialization and callback choices. Each call returning storage still gives the caller a distinct owner. The command with `--verify` regenerates the proof and compares the saved file as text. It never executes the supplied certificate.

The proof starts at the selected function. Other code in the file can have a different project verdict. A failed admission can mean unsupported syntax, imprecision, a budget stop or an actual error. It supplies no witness of its own.

## The guaranteed subset

The source reader expects one ASCII file of ordinary procedure declarations, function declarations and pure callback type aliases with a `main`, without imports, annotations, comments or directives. Each certified `fn` takes positional `int`, `u8`, `[]int`, `[]u8` or first-order pure callback arguments and returns one scalar or one slice. A type parameter such as `$T` in a scalar or slice input can be specialized to `int` or `u8`. The reader admits the following forms when Thor has checked the function.

| Form | Logical interpretation |
| --- | --- |
| Nonempty literal-size `make`, local alias, literal slice or subslice | Each successful allocation has a fresh generation. Aliases share it. A projection can be any contained view, including an empty one. |
| Literal-index read or store, `len`, comparison with a decimal literal | Each actual element access must be within live storage after the bounds check. Length reads inspect only the header. Only local storage may be written. |
| Braced `if`, nested blocks, scalar return, whole-owner return | Both arms must satisfy the contract. An infeasible branch can therefore prevent a certificate. A subview has no whole-owner guarantee. |
| `delete(x)`, `defer delete(x)`, scoped binding | Immediate releases require a live whole local owner. A defer executes when its enclosing scope exits, in reverse registration order, including early returns. |
| Direct calls, scalar composition, explicit slice bindings | A callee borrows even a caller-owned argument. Normal return restores the caller's storage and can transfer one new whole owner. Bind an allocating argument to a name before passing it. |
| Pure callbacks, aliases and forwarding | Each call checks all the listed targets at the same concrete signature. Passing a callback through a helper preserves the entire set. |

The reader declines recursion, opaque or nil targets, callbacks taking callbacks, header rebinding, shadowing, named results, loops and nested owners. It limits input to 1,024 syntax nodes, 1,024 statement visits across paths and specializations, 32 paths and small decimal literals. Lean charges each distinct graph entry once for its normalized body and the target links at each call. Certification allows 4,096 units. These are offline admission limits. The production vet search budgets are unchanged.

## Proof boundary

* [VetFn](../../proofs/VetFn.lean) relates a set of live local generations to actual extents for every valid caller. Each index that passes its bounds check is inside the original allocation. A scalar exit restores the initial extents. Releasing a returned whole owner must restore them as well. Allocation failure and bounds traps end a path. Cleanup is required on normal exits.
* [VetFloor](../../proofs/VetFloor.lean) proves soundness and completeness for the normalized model. For any budget, acceptance is equivalent to being within budget **and** satisfying the concrete memory obligations for every caller. The model requires every branch and every possible contained view to work. This is stricter than safety on just the reachable inputs of a particular program. A separate theorem, `walk_checks`, establishes both safety and cleanup of the ordinary buffer-loop family for every positive length and every valid suffix offset.
* [VetScope](../../proofs/VetScope.lean) proves that scheduling releases at block exit preserves the obligations. The `scoped_floor` theorem extends the equivalence to paths with deferred releases. [VetCall](../../proofs/VetCall.lean) constructs a child frame for live, possibly overlapping arguments and maps a returned generation to the caller's next free slot, even if the callee used private temporaries first.
* [VetCompose](../../proofs/VetCompose.lean) checks a finite acyclic graph. `graph_floor` characterizes acceptance of a nonempty graph within budget. `forwarded_coverage` and `callback_coverage` check forwarding and dispatch. `dispatch` supplies the chosen callee's proof for the borrowed frame. `resume_parent` shows that a normal return satisfies the caller's continuation. Each successful graph certificate instantiates the theorem using kernel reduction.
* [VetStorage](../../proofs/VetStorage.lean) provides rules for unsigned narrowing, checked byte counts, generation changes on growth, borrowed byte ranges, field updates and invalidation at frame exit or arena reset. These lemmas have explicit premises. They do not establish that every Rust operation supplies those premises.
* [VetVerdict](../../proofs/VetVerdict.lean) proves the final decision rule. Startup must be established. A feasible violation takes priority. An incomplete search needs an independent whole-entry proof to certify safety. Rust uses generated decision tables. Path coverage, feasibility, SDK identity and contract evidence are supplied by the analyzer.
* [ThorLower](../../proofs/ThorLower.lean) proves preservation of ordered events and result selection for a model of short-circuiting, branches, early exits and nested cleanup. [Translation tests](../../tests/test_translation_validation.py) compare native observations with this model for 128 combinations in three build modes.

The theorems start at normalized operations. The parser, path extraction, type and target resolution, connection to generated Odin, backend, runtime and allocator remain trusted. In particular, the checker cannot establish whether a caller supplied a dangling input. Disabling bounds checks removes a premise of the access theorem.

## Recheck

```sh
python3 tools/build_compiler.py
python3 tools/check_vet_proof.py --compiler rust/target/release/thor-rust
python3 tools/test_compiler.py --match 'tests\.test_(fn_certificates|fn_composition|translation_validation|vet_certificates|vet_source_proof)\.'
```

The proof command checks the Lean modules, inspects the dependencies of the main theorems, checks the generated Rust tables and compares vet with the ordinary buffer plans. The tests exercise positive and negative source controls and kernel replay when Lean is installed.

## Validation on macOS arm64

The first December 13, 2026 comparison used the release build of `e6b6762` and
the candidate on the same machine. Each compiler used its own initially
empty temporary cache. We alternated which binary ran first per project
and reversed the order for the repeat. Every run used
`vet --unverified -json-errors` with profiling. Times sum the 30 bundled
examples and 22 local projects.

| Pass | Previous wall time | Updated wall time | Previous verdict phase | Updated verdict phase |
| --- | ---: | ---: | ---: | ---: |
| First | 78.881 s | 79.341 s | 688 ms | 691 ms |
| Repeat | 23.988 s | 24.064 s | 669 ms | 669 ms |

All 52 projects received the same safe verdict, with no leak findings,
unverified lifetimes or cleanup budget stops. The lifetime cache had 52
misses on each first pass and 51 hits on each repeat. These are observations
from one machine. The timing includes backend work. The project verdicts
do not imply that all 52 programs are in the certificate subset.

A second comparison on the same machine used the preceding single-function
checker as the baseline and the composition changes as the candidate.
The 52 verdicts and diagnostic counts were unchanged. Each compiler again
saw 52 initial misses and 51 repeat hits.

| Pass | Before calls | With calls | Previous verdict phase | Updated verdict phase |
| --- | ---: | ---: | ---: | ---: |
| First | 76.016 s | 76.564 s | 688 ms | 678 ms |
| Repeat | 24.156 s | 24.072 s | 677 ms | 675 ms |

These timings measure ordinary vet. Certificate extraction and Lean replay
run only on explicit request.
