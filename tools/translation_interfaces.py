"""Report dependency evidence without turning a digest into a behavioral proof."""

import hashlib
import json
import os
from pathlib import Path
import re
import platform
import shutil

if __package__:
    from .translation_lex import scan_source
    from .translation_sites import Outside, require
else:
    from translation_lex import scan_source
    from translation_sites import Outside, require


def digest(data):
    return hashlib.sha256(data).hexdigest()


def identity(value):
    return digest(json.dumps(value, sort_keys=True, separators=(',', ':')).encode())


def sdk_directory(root):
    # Mirror cli::odin_option for the verifier, which passes no --odin flag.
    # A wrapper or an SDK overlay cannot be identified by the executable path.
    if os.environ.get('ODIN_ROOT'):
        return Path(os.environ['ODIN_ROOT']).resolve()
    local = root / 'odin' / ('odin.exe' if os.name == 'nt' else 'odin')
    override = os.environ.get('THOR_ODIN')
    binary = shutil.which(override or (str(local) if local.is_file() else 'odin'))
    return Path(binary).resolve().parent if binary else None


def package_id(directory):
    """Fingerprint direct source members, including platform alternatives."""
    if directory is None or not directory.is_dir():
        return None
    members = {}
    for p in directory.iterdir():
        if p.suffix in ('.odin', '.thor'):
            if p.is_symlink() or not p.is_file():
                return None
            members[p.name] = digest(p.read_bytes())
    return identity(members) if members else None


# Published preconditions and outcomes of the native implementation units.
# Operation-specific API and generated-role clauses refine these contracts.
# Assumptions apply to initialized, well-typed inputs under the selected ABI.
# Any panicking primitive stops this path. Only a declared status permits a
# recoverable failure. A digest pins which implementation we are assuming.
CONTRACTS = {
    'allocsize': ('Nonnegative counts, valid type size and alignment.',
                  'Return representable storage extents or stop before allocation on overflow.'),
    'app': ('Valid deployment layout and allocator.',
            'Resolve application-relative paths, preserving the allocation result and platform errors.'),
    'basic': ('The operation-specific input, callback and ownership requirements below hold.',
              'Use the selected overload, input order and declared result layout. Preserve status and IO.'),
    'big': ('Live initialized operands and allocator, unique mutable destination. Division requires a nonzero divisor.',
            'Exact integer or normalized rational results. Preserve borrowed operands, explicit status and owner lifetimes.'),
    'comprehension': ('Live input, private accumulator and compatible elements. Type witnesses are unevaluated.',
                      'Append once per accepted element, preserve order, finish with the selected representation or stop.'),
    'debug_memory': ('One selected entry point, valid source map and backing allocator.',
                     'Start tracking before the body. Preserve successful allocator effects and report mapped events.'),
    'debug_memory_trace': ('Tracking is enabled with a supported stack unwinder.',
                           'Record allocation traces in addition to the basic tracking observations.'),
    'eval': ('Fresh isolated evaluation context, valid type and value descriptors.',
             'Encode values in declaration order or report evaluation failure. No partial result is published.'),
    'format': ('Stationary initialized builder, valid borrowed fields and typed format options.',
               'Write in field order. A borrowed view expires on mutation. Owned output survives builder destruction.'),
    'graph': ('Supported typed graph with valid interior references and compatible allocator.',
              'Preserve sharing, interior offsets and cycles in a fresh graph or report failure. Free each backing once.'),
    'hash': ('Supported value and schema, selected algorithm, stable addresses for identity-sensitive inputs.',
             'Fold the canonical byte stream in order or report failure. Collisions are permitted.'),
    'intrinsics': ('Well-typed specialized query.',
                   'Resolve the declared type without evaluating a callback or reading an element.'),
    'numeric': ('Representable operands in the requested type and valid operation domain.',
                'Apply the selected numeric or parse operation with its specified conversion and error policy.'),
    'optional': ('Typed payload and corresponding status.',
                 'Inspect status once. Preserve success payload or select the failure continuation.'),
    'parallel': ('Valid nonescaping captures, disjoint writes, terminating callback and thread-compatible allocators.',
                 'Dispatch the selected value or action adapter with the recorded spread policy and result types.'),
    'parallel/native': ('Independent jobs, private scratch, OS progress, start publishes inputs and join publishes writes.',
                        'Reject negative counts. Fall back locally on work, task or thread shortage. Join and destroy all starts before return. Output allocation failure stops.'),
    'pure': ('Valid borrowed inputs and scratch lifetimes. Returned trees have authorized ownership.',
             'Promote escaping data before reclamation. Private allocator state cannot escape.'),
    'scoped': ('Final live owner or empty slot with allocator provenance.',
               'Release that final owner once on normal scope exit and restore the saved context.'),
    'sequence': ('Live container and a valid length with the selected bounds policy.',
                 'Widen and normalize the index once. Distinguish element and endpoint checks.'),
    'sets': ('Hashable keys and valid borrowed backing for each retained key.',
             'Preserve membership, collapse duplicates and retain borrowed keys. Enumeration order is unspecified.'),
    'shared': ('Live tickets and an operation allowed by the shared access protocol.',
               'Serialize ticket operations, exclude conflicting access and finalize the last owner once.'),
    'temporaries': ('Reserved registration capacity and valid string owners.',
                    'Keep each registered temporary live through use, then release with its recorded allocator.'),
    'typeinfo': ('Matching target ABI and available type metadata.',
                 'Report actual types, offsets, alignment, sizes and field order.'),
    'worker_copy': ('Live supported payload with a permitted copy schema.',
                    'Copy to an isolated snapshot and release it after use, or stop on failure.'),
    'workers': ('Matching tickets, disjoint mutable ranges, synchronized handoff and terminating actions.',
                'Run each submitted action once unless cancelled before send. Join before reclamation. Queues return in submission order.'),
}

# Canonical LF sources, direct non-test members. Do not learn new pins during replay.
RUNTIME_PINS = {
    'allocsize': '18b56ae93abef197ceb3081d80679f669ccff50dddb8d634b50d21f817fcf58e',
    'app': '789f62e5b6300604144b6ce3065aa76ffd0290aaf984799dd78597cfb0cb0c70',
    'basic': '203d88ee1c94308fe671c47a111ee610ab16f6753244567e057ba6c8e7490f1f',
    'big': '70dc21d028987f236d471cd9f39bccdba6c36730bff446d9c6842cbc525fd855',
    'comprehension': 'afacb54ea09fcb326ff835c740f76372d0c93504eefe35a3378230d625d18dd3',
    'debug_memory': '9e468f8125e3e52afeaad15db841717f6a771f43bccde0c75e5e0e8156bfcc3b',
    'debug_memory_trace': '59d81df6e5ab89941c4cb6165d225d8ff445429ea164bc1031f0cfd35eeb38ab',
    'eval': 'f37eb93a113c7a6f6289dbde8ec3b3a7473f38c2f7f143f71488b373bf460749',
    'format': 'fcedcf98a1629b0ffbca6d5e8ace6d0f22b91bee4e555532ce3cb09864ef8b22',
    'graph': '1c2fdedce098ed97d9bd94ee2d94379b767082426dbd4fbb889de227ad2def22',
    'hash': 'cd647a2e8792e0b36250f5163ea54c2523bfdf28dd1334ff9448a068a6d97fc0',
    'intrinsics': '0030cc4c714fe8a752928b07afae45cdcad043a40b934eea70e1028e9676a566',
    'numeric': 'b9b3abcc5016f44ea093bd622da805aec4835e4e8e3fa9225ae6b9049c37c6b4',
    'optional': 'eb6e628473d11543b040b7536499a78ba57bcc5c6aa9d6fb6a6847704fb8d084',
    'parallel': 'bf40f5234a022898d4cc72b065afd92a2bb7f19140e7b66a528f32f07b22dcc0',
    'parallel/native': '9cdc09f0a04731fbba8dd1576e0e62f46ae394509639cd135ca0a2121cce75b5',
    'pure': '1e29ad919cecb57df7b80cafc8bf622b07d9c3d0e1c24c24bef8c1dc77904f39',
    'scoped': 'e567406c6b07f275043e9f0840cacf5a9e5dfbd2b96c544be2181c0f021f8783',
    'sequence': 'ebc2421aacc637aeb55aeab2797a8da797ad767a24de698ecd4aa488d23967c6',
    'sets': '90dc5d950af1ef93d505912de88ee874b4e044ba39ff7fc1cd4b2814691ffd35',
    'shared': '8260d5f3f371f13da20c46ff3e42f5650ea4eafab0514d4c637c9d0ed8c93e85',
    'temporaries': '839a6b0bba4795e01115d755e90c5f61070e8b0c70cceb751a1fe2bc17b89629',
    'typeinfo': '11e57677a50cf903a0cbe82964240dd3f61014bf5fb9f82b5823b8679d97229d',
    'worker_copy': 'e26152742b07824af792843dfa498d49dc2963524787e9a406cf20642bbbb31c',
    'workers': '8296db6793d572e3125049eb6b9e93bb21095f72b1ee76a2fc038a5ac3b8021f',
}


def reviewed(path, directory):
    """Require a published contract for this exact implementation."""
    require(path in CONTRACTS and path in RUNTIME_PINS, f'no native contract for {path}')
    sources = {p.name: digest(p.read_bytes().replace(b'\r\n', b'\n')) for p in directory.iterdir()
               if p.suffix in ('.odin', '.thor') and not p.stem.endswith('_test')}
    require(identity(sources) == RUNTIME_PINS[path], f'unreviewed runtime implementation {path}')
    return dict(requires=CONTRACTS[path][0], outcomes=CONTRACTS[path][1], implementation='assumed')


def interface(label, root, sdk):
    family, _, path = label.partition(':')
    valid = re.fullmatch(r'[a-zA-Z0-9_]+(?:/[a-zA-Z0-9_]+)*', path)
    if family in ('thor', '__thor_runtime') and valid:
        folder = root / 'runtime' / path
        kind = 'thor-runtime'
    elif family in ('core', 'base') and valid:
        folder = sdk / family / path if sdk else None
        kind = 'odin-sdk'
    else:
        return dict(kind='foreign-or-custom', status='contract-required')
    fingerprint = package_id(folder) if folder and folder.resolve() == folder.absolute() else None
    item = dict(
        kind=kind, status='trusted' if fingerprint else 'unidentified', direct_sources_sha256=fingerprint
    )
    if path == 'parallel/native' and kind == 'thor-runtime':
        item.update(
            model='ThorParallel.cover',
            protocol='ThorWorkers.completion',
            reconstruction='ThorWorkers.in_order',
            scheduler='ThorSchedule.outputs',
            progress='ThorSchedule.terminates',
            assumptions=[
                'each successfully started thread runs to completion exactly once',
                'thread start publishes captured inputs and join publishes completed writes',
                'valid worker allocator, thread-local scratch and no escaping temporary storage',
                'disjoint writes and valid captures',
                'join before worker resources are released',
                'native thread and allocator behavior',
            ],
        )
    return item


def calls(unit, packages=None):
    """The declaration reader handles qualifiers and shadowing, not spelling."""
    result = []
    # The structural ledger has already resolved the unit.
    for i, kind in enumerate(unit.kinds):
        if kind != 'Call':
            continue
        node = unit.ns[i]
        target = unit.role(i, 'callee')
        if target is not None and unit.kinds[target] == 'Selector':
            target = unit.role(target, 'field')
        try:
            require(target in unit.references, 'callee has no direct binding')
            key = unit.references[target].resolve()
        except Outside as exc:
            key, status = None, str(exc)
        else:
            package, _, member = key.partition('::')
            if ':' not in package:
                continue
            if key in OPERATIONS and (packages is None or packages.get(package, {}).get('status') == 'trusted'):
                status = 'trusted-interface'
            else:
                status = 'contract-required'
        result.append(
            dict(
                node=i,
                span=[node['start'], node['end']],
                args=node['lists'].get('args', []),
                binding=key,
                status=status,
            )
        )
    window_paths(unit, result)
    return result


# Trust is explicit at the implementation boundary. The names on the left
# are identities from paired resolution, never selectors guessed from text.
HELPERS = {
    'pure': 'Provide isolated temporary storage and explicit result promotion.',
    'sequence': 'Widen before normalization. Check the final access against its index or slice domain.',
    'scoped': 'Register the final binding slot and retain its cleanup context.',
    'release-final-slot': 'Release the final owner on scope exit. A transferred slot is empty.',
    'initialize': 'Initialize private scratch before executing the body.',
    'allocator': 'Use the private scratch allocator inside the body.',
    'cleanup': 'Destroy scratch after result materialization on returning paths.',
    'promote-result': 'Preserve contents in independent escaping storage. Owned tree occurrences can be duplicated.',
    'format': 'Format evaluated arguments in order with the selected formatter and allocator.',
    'builder': 'Append accepted items once in iteration order and transfer the completed container.',
    'temporaries': 'Retain temporaries through the last use and clean up on normal exit.',
    'numeric': 'Use the type-specific numeric operation with Thor overflow and allocation rules.',
    'optional': 'Inspect status once and preserve the success payload or run the selected fallback.',
    'generic-library': 'Pinned generic type checks have no runtime effects.',
    'aggregate-library': 'Pinned aggregate validation has no runtime effects.',
    'type-library': 'Pinned scalar validation has no runtime effects.',
    'metadata': 'Resolve compile-time type metadata in the selected SDK.',
    'meta': 'Resolve compile-time type metadata in the selected SDK.',
    'builtin': 'Use the selected Odin builtin definitions.',
    'import': 'Use the same package initialization and exported definitions.',
    'big-runtime': 'The private runtime import denotes the same pinned big-number package.',
    'source': 'Resolve source locations against the SDK runtime.',
    'fmt-import': 'Use the SDK formatter.',
    'print': 'Preserve the value, stream and order of observable printing.',
}

# Each line groups only operations with the same relevant boundary.
API = {
    'core:fmt': [
        ('print println printf', 'Read arguments during the call and write formatted output to stdout.'),
        ('eprint eprintln eprintf', 'Read arguments during the call and write formatted output to stderr.'),
    ],
    'core:os': [
        ('stdin', 'Borrow the process input handle.'),
        ('read', 'Borrow handle and writable buffer, preserve the count and error.'),
        ('read_entire_file', 'Preserve success status. Caller owns the allocated file contents on success.'),
    ],
    'core:slice': [
        ('clone', 'Allocate a shallow copy. Preserve element aliases and allocator errors.'),
        ('sort_by', 'Mutate the input permutation in place with a consistent comparator. No stability promise.'),
    ],
    'core:strings': [
        ('has_prefix has_suffix contains index last_index', 'Read borrowed strings and return a scalar.'),
        ('fields_iterator', 'Advance the supplied string on each test and return a borrowed field and presence flag.'),
    ],
    'core:time': [
        ('now', 'Sample the same external clock once at the call site and return a Time.'),
        ('since', 'Sample that clock once and return the Duration since the supplied Time.'),
        ('duration_seconds', 'Convert a Duration to f64 seconds with SDK rounding.'),
    ],
    'core:math/rand': [('shuffle', 'Permute the borrowed slice in place, consuming the same generator state.')],
    'core:math': [('sqrt sin cos tan round hypot to_radians', 'Preserve typed SDK arithmetic including rounding.')],
    'core:sys/info': [('cpu_core_count', 'Preserve count and status from the environment.')],
    'core:thread': [
        ('create', 'Return a handle on success or nil on failure. No worker runs before start.'),
        ('start', 'Publish initialized task state and run the new thread entry once.'),
        ('join', 'Wait for completion and publish the writes to the joining caller.'),
        ('destroy', 'Release the joined thread with the original management allocator.'),
    ],
    'core:mem': [('copy', 'Copy between valid ranges with the SDK overlap rules.'),
                 ('alloc resize free', 'Require allocator provenance and preserve size, alignment and error behavior.')],
    'thor:big': [
        ('Integer Rational Error', 'Use the declared number representation and error tags.'),
        ('parse_integer parse_rational', 'Parse exact values, report success and return caller-owned storage.'),
        ('fraction from_integer clone numerator denominator', 'Return an independent exact value owned by the caller.'),
        ('set_fraction try_set_fraction', 'Replace the destination on success. Preserve it on a reported error.'),
        ('destroy', 'Release the unique owner and clear its storage.'),
        ('is_zero equal', 'Compare numeric values without modifying them.'),
        ('to_string', 'Format a borrowed value into a caller-owned string.'),
    ],
    'thor:basic': [
        ('print', 'Write arguments with separator, terminator and flush behavior in order.'),
        ('sorted', 'Borrow input, allocate shallow permutation ordered by less. Caller releases the result.'),
        ('fmap', 'On successful allocation map once in order into a caller-owned slice.'),
        ('filter', 'Preserve accepted elements in order as shallow copies in a caller-owned slice.'),
        ('sum', 'Use typed sum and zero for empty input. Big numbers use the big library.'),
        ('and or', 'Evaluate arguments before short-circuit reduction. Empty identities are true and false.'),
        ('zip', 'Borrow named lanes through the shortest column as a structure-of-arrays view.'),
        ('pmap', 'Complete disjoint chunks synchronously and retain input order in owned output.'),
        ('Deep_Error', 'Use the graph runtime error enumeration.'),
        ('deepclone', 'On success return a heap graph with interior references and sharing preserved.'),
        ('deepfree', 'Release one complete cloned graph with its original allocator.'),
        ('scoped_arena', 'Destroy the arena at lexical exit. No allocation may escape its lifetime.'),
        ('hash try_hash', 'Respect the selected algorithm and supported value semantics including pointer identity.'),
        ('_int _i64 _uint _u64 _i128 _i32 _i16 _i8 _u32 _u16 _u8 _f32 _f64 _bool', 'Borrow text and preserve both converted value and parse status.'),
        ('_string', 'Produce owned encoded or formatted text and preserve allocation status.'),
        ('clone', 'Shallow value copy with shared referenced storage and allocator status.'),
        ('split', 'Allocate an owned outer slice of borrowed string views.'),
        ('join', 'Allocate caller-owned joined text with the requested separator.'),
        ('input read', 'Preserve input effects and status, including ownership of partial line data.'),
        ('to_set to_slice', 'Return a shallow owned container. Key storage is borrowed and iteration order unspecified.'),
    ],
    'thor:app': [('resource_path', 'Resolve resources relative to the application and preserve allocation behavior.')],
    'thor:pure': [('clone', 'Return an independent owned result under the checked input contract.')],
    'thor:intrinsics': [('result_type_of', 'Use the specialized result type without running the expression.')],
}
# External enum selectors are tied to the expected type. They never
# participate in wildcard imports or unqualified local lookup.
ENUM_MEMBERS = {
    'thor:basic::Deep_Error': frozenset((
        'None Unsupported_Type Unsupported_Reference Invalid_Data Invalid_Allocator '
        'Allocation_Failed Size_Overflow Free_Failed'
    ).split()),
    'thor:big::Error': frozenset((
        'None Invalid_Text Division_by_Zero Out_Of_Memory Invalid_Allocator '
        'Integer_Overflow Backend_Failure Invalid_Exponent Invalid_Shift'
    ).split()),
}
OPERATIONS = {package + '::' + name: law for package, entries in API.items()
              for names, law in entries for name in names.split()}


for enum, members in ENUM_MEMBERS.items():
    for member in members:
        OPERATIONS[enum + '.' + member] = OPERATIONS[enum]


def support_imports(data, thor):
    # The supported shim grammar has one literal path per import. Keep the
    # source and target lists distinct, including generated package redirects.
    tokens = [t.text for t in scan_source(data, thor=thor) if not t.trivia]
    paths = []
    for i, t in enumerate(tokens):
        if t != 'import':
            continue
        j = i + 1
        if j < len(tokens) and not tokens[j].startswith('"'):
            j += 1
        require(j < len(tokens) and re.fullmatch(r'"[\w]+:[\w/.-]+"', tokens[j]),
                'unsupported support package import')
        paths.append(tokens[j][1:-1])
    return paths


def tree_identity(folder):
    """One coarse trust boundary includes inactive and transitive sources."""
    require(folder.is_dir() and folder.resolve() == folder.absolute(), f'unidentified library tree {folder.name}')
    members = {}
    def fail(err):
        raise Outside(f'cannot enumerate library tree: {err}')
    for parent, dirs, files in os.walk(folder, onerror=fail):
        for name in dirs:
            require(not (Path(parent) / name).is_symlink(), f'linked library directory {name}')
        for name in files:
            if name.endswith(('.odin', '.thor')):
                p = Path(parent) / name
                require(p.is_file() and not p.is_symlink(), f'unidentified library member {name}')
                members[p.relative_to(folder).as_posix()] = digest(p.read_bytes())
    require(members, f'empty library tree {folder.name}')
    return dict(status='trusted', members=len(members), sources_sha256=identity(members))


def manifest(root, labels, helpers=()):
    sdk = sdk_directory(root)
    packages = {k: interface(k, root, sdk) for k in sorted(set(labels))}
    return dict(
        schema=2, packages=packages, helpers=sorted(set(helpers)),
        assumptions=[
            'SDK selection, native backend, platform, system calls and dependencies behind library interfaces',
            'source identities include platform alternatives and do not prove implementations',
            'external behavior, allocation failures and effects are trusted only as specified',
        ],
    )


def complete(root, labels, roles, external, mode):
    # Lazy import keeps the program grammar independent of the name resolver.
    if __package__:
        from .translation_names import BUILTIN
    else:
        from translation_names import BUILTIN
    labels = set(labels)
    missing = roles - HELPERS.keys()
    require(not missing, f'unclassified trusted helper roles: {sorted(missing)}')
    bindings = {}
    for key in sorted(set(external)):
        if key.startswith('builtin/'):
            require(key[8:] in BUILTIN or key in ('builtin/context.allocator', 'builtin/context.temp_allocator'),
                    f'unknown primitive {key}')
            law = 'Odin primitive semantics for this target, allocator and build configuration.'
            label = 'base:builtin'
        else:
            require(key in OPERATIONS, f'no declared library interface for {key}')
            label = key.partition('::')[0]
            law = OPERATIONS[key]
        labels.add(label)
        bindings[key] = dict(package=label, status='trusted', contract=law)
    # The SDK is one trusted implementation unit. In contrast, follow
    # the Thor runtime's own package edges down to that boundary. Include
    # platform alternatives conservatively. Inspect each package only once.
    transitive = []
    seen = {}
    pending = sorted(labels)
    while pending:
        family, _, path = pending.pop().partition(':')
        if family not in ('thor', '__thor_runtime') or path in seen:
            continue
        require(re.fullmatch(r'[a-zA-Z0-9_]+(?:/[a-zA-Z0-9_]+)*', path),
                f'invalid runtime package {path}')
        folder = root / 'runtime' / path
        require(folder.resolve() == folder and package_id(folder), f'cannot identify runtime package {path}')
        seen[path] = reviewed(path, folder)
        for src in sorted(folder.iterdir()):
            if src.suffix not in ('.odin', '.thor') or src.stem.endswith('_test'):
                continue
            for label in support_imports(src.read_bytes(), src.suffix == '.thor'):
                transitive.append([path + '/' + src.name, label])
                if label not in labels:
                    labels.add(label)
                    pending.append(label)
    result = manifest(root, labels, roles)
    result['runtime_imports'] = transitive
    result['runtime_contracts'] = dict(sorted(seen.items()))
    result['declared_interfaces'] = {
        key: law for key, law in OPERATIONS.items() if key.partition('::')[0] in labels
    }
    for label, item in result['packages'].items():
        require(item['status'] == 'trusted', f'cannot identify a direct library dependency: {label}')
    sdk = sdk_directory(root)
    require(sdk is not None, 'no SDK identity for native primitives')
    trees = {name: tree_identity(path) for name, path in
             [('base', sdk / 'base'), ('core', sdk / 'core'), ('runtime', root / 'runtime')]}
    contracts = {k: dict(status='trusted', contract=HELPERS[k]) for k in sorted(roles)}
    result.update(bindings=bindings, helper_contracts=contracts, trees=trees, comptime=mode,
                  host=[platform.system(), platform.machine()], boundary='trusted-implementations')
    return result


def service_manifest(src, dst, mode):
    """Called only after deriving both complete files in ThorServiceInput."""
    root = Path(os.environ.get('THOR_ROOT', Path(__file__).resolve().parents[1])).resolve()
    edges = dict(source=support_imports(src, True), target=support_imports(dst, False))
    labels = set(edges['source'] + edges['target'])
    result = complete(root, labels, set(), (), mode)
    result['imports'] = edges
    result['evidence_sha256'] = identity(result)
    return result


def dependency_report(files, mode, external=(), support=None, native=()):
    root = Path(os.environ.get('THOR_ROOT', Path(__file__).resolve().parents[1])).resolve()
    labels, roles, edges = set(), set(), []
    support = support or {}
    for key, streams, ledger in files:
        for side, parts in ledger.items():
            words = streams[side]
            for role, tokens in occurrences(words, parts):
                if role:
                    roles.add(role)
                if tokens[0] == 'import':
                    for word in tokens:
                        if word.startswith('"') and ':' in word:
                            edges.append([key, side, word[1:-1]])
    for rel, pair in sorted(support.items()):
        labels.add('thor:' + Path(rel).parent.as_posix())
        for side, imports in pair['imports'].items():
            edges.extend([rel, side, label] for label in imports)
    for rel in native:
        labels.add('thor:' + Path(rel).parent.as_posix())
    for key, side, label in edges:
        if label.startswith('__thor_project:'):
            # Local application redirects are checked by paired resolution.
            if key in support:
                require(side == 'target' and label in {p['package'] for p in support.values()},
                        f'unknown support redirect {label}')
            continue
        labels.add(label)
    result = complete(root, labels, roles, external, mode)
    result.update(ledger='ThorInterfaces.uses', imports=edges, native_inputs=list(native), generated=support)
    result['evidence_sha256'] = identity(result)
    return result


def project_manifest(project, external=()):
    files = ((key, dict(source=plan.source, target=plan.target), project.evidence[key]['accounting'])
             for key, plan in project.plans.items())
    return dependency_report(files, project.mode, external, project.trusted, project.native_inputs)


def program_manifest(unit, parts):
    if __package__:
        from .program_accounting import scan
    else:
        from program_accounting import scan
    streams = dict(source=scan(unit.raw), target=scan(unit.odin, target=True))
    external = ['core:fmt::println'] if any(x['role'] == 'print' for x in parts['source']) else []
    return dependency_report([(unit.path.name, streams, parts)], unit.mode, external)


def occurrences(words, parts):
    for part in parts:
        a, b = part['tokens']
        if part['kind'] == 'trusted' or words[a].text == 'import':
            role = part['role'] if part['kind'] == 'trusted' else ''
            yield role, [w.text for w in words[a:b]]


def check_ledger(expr, words, parts, quote):
    # Run in the very same script as the proof of Covers for this ledger.
    def item(role, xs):
        return '(' + quote(role) + ',[' + ','.join(map(quote, xs)) + '])'
    uses = ','.join(item(role, xs) for role, xs in occurrences(words, parts))
    return f'example : ThorInterfaces.uses ({expr}) = [{uses}] := by decide +kernel\n'

# Checked fragment of the same window protocol as memory_raylib.rs. These
# signatures describe values at the call boundary, not the foreign ABI.
WINDOW = {
    'InitWindow': ('cold', 'pending', ('dimension', 'dimension', 'retain-static')),
    'IsWindowReady': ('pending', 'ready', ()),
    'BeginDrawing': ('ready', 'drawing', ()),
    'DrawText': ('drawing', 'drawing', ('borrow-text', 'coordinate', 'coordinate', 'dimension', 'color')),
    'EndDrawing': ('drawing', 'ready', ()),
    'CloseWindow': ('ready', 'closed', ()),
}
RAY = 'vendor:raylib::'


def argument(unit, pos, mode):
    words = [t.text for t in unit.t.between(*pos)]
    value = words[0] if len(words) == 1 else ''
    if mode in ('retain-static', 'borrow-text'):
        # Deliberately limit this witness to plain, unescaped literals.
        if re.fullmatch(r'"[^"\\\x00]*"', value):
            return 'static'
    elif mode in ('dimension', 'coordinate'):
        if re.fullmatch('0|[1-9][0-9]{0,9}', value):
            if mode == 'dimension':
                return 'literal' if 1 <= int(value) <= 4096 else 'outside-range'
            if int(value) < 2 ** 31:
                return 'literal'
    elif mode == 'color' and len(words) == 3 and words[1] == '.':
        # Only known constants from the resolved package. A similarly
        # spelled selector on a local record provides no such evidence.
        if words[2] in ('RED', 'WHITE', 'BLACK', 'BLUE', 'GREEN', 'RAYWHITE'):
            end = pos[1]
            for i, ref in unit.references.items():
                if unit.ns[i]['end'] == end and unit.ns[i]['start'] == end - len(words[2]):
                    try:
                        if ref.resolve() == RAY + words[2]:
                            return 'constant'
                    except Outside:
                        pass
    return 'needs-proof'


def window_site(unit, site):
    name = site['binding'][len(RAY):]
    before, after, params = WINDOW[name]
    evidence = dict(interface='raylib-window-v1', before=before, after=after,
                    parameters=list(params), arguments=[], order='needs-path')
    args = site['args']
    if len(args) != len(params):
        evidence['shape'] = 'arity-mismatch'
    else:
        evidence['arguments'] = [argument(unit, pos, mode) for pos, mode in zip(args, params)]
        evidence['shape'] = ('needs-proof' if any(x in ('outside-range', 'needs-proof')
                                                 for x in evidence['arguments']) else 'matched')
    site['protocol'] = evidence


def guard(unit, call):
    # Only model the success continuation when the other branch terminates
    # immediately. A plain query or a test with an empty body proves nothing.
    negate = unit.ns[call]['parent']
    branch = unit.ns[negate]['parent']
    if branch < 0 or unit.kinds[negate] != 'Unary' or unit.kinds[branch] != 'If':
        return None
    n = unit.ns[branch]
    if (unit.role(branch, 'cond') != negate or unit.role(negate, 'expr') != call
            or unit.role(branch, 'else') is not None or unit.role(branch, 'init') is not None):
        return None
    if unit.t.spelling((unit.ns[negate]['start'], unit.ns[call]['start'])).strip() != '!':
        return None
    body = unit.role(branch, 'body')
    if body is None or unit.kinds[body] != 'Block' or len(unit.children[body]) != 1:
        return None
    leave = unit.children[body][0]
    if unit.kinds[leave] == 'Return' and not unit.ns[leave]['lists'].get('values'):
        return branch
    return None


def window_paths(unit, sites):
    # Never concatenate calls across procedures, nested expressions,
    # conditionals or loops. Unknown effects interrupt the entire witness.
    statements = {}
    for site in sites:
        key = site['binding'] or ''
        if not key.startswith(RAY) or key[len(RAY):] not in WINDOW:
            continue
        window_site(unit, site)
        call = site['node']
        if key == RAY + 'IsWindowReady':
            stmt = guard(unit, call)
        else:
            stmt = unit.ns[call]['parent']
            if unit.kinds[stmt] != 'ExpressionStatement' or unit.role(stmt, 'expr') != call:
                continue
        if stmt is not None:
            statements[stmt] = site
    if not statements:
        return
    for proc, kind in enumerate(unit.kinds):
        if kind != 'Procedure':
            continue
        body = unit.role(proc, 'body')
        if body is None or unit.kinds[body] != 'Block':
            continue
        path = [statements.get(i) for i in unit.children[body]]
        if not path or any(s is None for s in path):
            continue
        phase = 'cold'
        problem = None
        for site in path:
            witness = site['protocol']
            if witness['before'] != phase or witness['shape'] != 'matched':
                problem = dict(at=site['span'], phase=phase, expected=witness['before'],
                               arguments=witness['shape'])
                break
            phase = witness['after']
        if not problem and phase != 'closed':
            problem = dict(at=unit.ns[proc]['roles']['body'], phase=phase, expected='closed')
        for ix, site in enumerate(path):
            site['protocol'].update(procedure=proc, step=ix, order='incomplete' if problem else 'matched')
            if problem:
                site['protocol']['obligation'] = problem
