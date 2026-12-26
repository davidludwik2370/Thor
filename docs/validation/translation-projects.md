# Core 8.11 · Project resolution

[Roadmap](translation-core.md#core-82813--cumulative-verification) ·
[Progress](translation-progress.md) ·
[Lean examples](../../tests/translation_projects.lean) ·
[Independent and native tests](../../tests/test_translation_projects.py)

## Guarantee

Given a normalized snapshot of a project, a root and any configuration in
the model, the package checker succeeds exactly when the project rules
hold. Every returned file is enabled and reachable, and every enabled
reachable file is present. For a use in such a file, target lookup retains
the source declaration's file and position, meaning and overload choices.

For example, suppose two libraries both import a third library that exports
a variable. The dependency closure contains that third library once.
A selective import and a qualified use of the same variable resolve to
the same defining site. The compiler validates its type without reading
its value or making a copy. A private declaration in another wildcard
import cannot take that slot. A public declaration inside an inactive
`when` arm **reserves** its name for conflict checking but supplies no
value. A file excluded by a build tag supplies neither names nor edges.

## Proof chain

| Module | Rule and independent check |
| --- | --- |
| [Configuration](../../proofs/ThorProjectConfig.lean) | `selection` relates the Boolean selector to file and directory mode, hidden files, both filename suffix orders, test and ignore tags, platform and architecture intersections, comma alternatives and project-name groups. |
| [Branches](../../proofs/ThorProjectChoice.lean) | `branches` compares recursive branch choice with flattened path tests. It preserves order, short-circuiting, repeated definitions and failure, even for empty arms. `reservations` and `potential_member` account for all possible public names. |
| [Paths](../../proofs/ThorProjectPaths.lean) | `normalization` compares a reversed component stack with forward traversal, including a parent beyond the logical root. A missing collection fails. The default qualifier comes from the normalized directory. An explicit alias changes the qualifier, and `_` removes it. |
| [Dependencies](../../proofs/ThorProjectGraph.lean) | `exact_closure` proves both directions against inductive reachability. Until closed, each round adds at least one vertex. The finite bound is derived from the root and all edge destinations, including missing directories. `once` and `cycle` cover duplicate paths and nonempty paths back to the start. |
| [File packets](../../proofs/ThorProjectUnits.lean) | `snapshot` compares filtering and elaborating source files with target packet generation. `dependency` derives edges from the imports of member files. Invalid rows remain visible until the root determines whether they matter. |
| [Interfaces](../../proofs/ThorProjectScope.lean) | `interface` compares a file-by-file export table with a scan of package members. `covers`, `isolation` and `no_reexport` check reservation, file privacy and absence of implicit re-exports. `live_storage` retains the entry itself. |
| [Bindings](../../proofs/ThorProjectBindings.lean) | `binding` compares lexical search with an indexed alias table. Explicit imports require active public names. Wildcards reserve potential exports. A blank import adds no package name. Inner declarations shadow imports and can mask qualifiers. |
| [Project checks](../../proofs/ThorProjectLink.lean) | `decision`, `rejection` and `source_file` characterize success, failure and membership. Every admitted edge leads to a populated package with a consistent declared name. `whole` and `complete_api` show that discarding unreachable files preserves every required interface. |
| [Program composition](../../proofs/ThorProjectProgram.lean) | `discovery` resolves by file ID. `request` replaces the caller's scope, catalog, spelling and file ID with derived values. `overload` and `origin` connect those entries to 8.7. `admission` and `composition` preserve checked calls and histories. `replay` uses the 8.9 demand and cache rules. `field` connects a project-selected operand to 8.10 formatting. |

The proofs quantify over arbitrary finite lists and trees. The generated
tests bound only the independent comparisons. They cover all 512 directed
graphs on three vertices, 216 tag configurations, 242 component paths,
eight branch configurations and 60 import and visibility combinations.
The 47 fixed examples include wrong providers, missing or extra edges,
leaked private declarations, inaccessible names and duplicate identities.

## Limits

The input supplies normalized path components, collection roots, classified
suffixes, typed conditional atoms, parsed files and declarations, lexical
locals and the typed descriptors used by earlier stages. The model evaluates
its guard language. More complex native predicates must already be reduced
to the correct atoms. Import edges come from enabled files. The model does
not make conditional imports inside `when` valid. The result determines
membership and bindings, without specifying native package initialization
order or executing foreign code.

Identity uses logical file IDs, source positions and canonical paths.
Agreement with physical symlinks, volume rules, overlays, the SDK snapshot,
the flag parser and actual tokens, and correspondence to Rust dispatch,
generated Odin and cache storage remain [8.12](translation-core.md#core-82813--cumulative-verification)
work. The 8.9 replay theorem still needs a sound store and a key that fixes
the helper environment. The body, ABI, effect, library and resource
assumptions of the earlier proofs still apply. Step 8.13 must show that
the entire valid grammar supplies these inputs and that the proofs compose
for every supported combination. The release inventory retains its open
production obligations.

## Reproduction

The native tests compare Thor and Odin when a provider changes from a
constant to a variable, compare cold and warm emission, retarget a collection
under `#run`, and check original diagnostic positions. Successful programs
run in checked, assertion-disabled and unchecked optimized modes.

```sh
python3 tools/build_compiler.py
python3 tools/test_compiler.py --match '^tests\.test_translation_projects\.'
python3 tools/check_vet_proof.py
python3 tools/translation_gate.py check
```
