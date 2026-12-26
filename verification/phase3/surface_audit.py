"""Exercise the independent readers on Phase 3 fixtures and bundled programs.

Run with LEAN_PATH pointing at the checked Phase 3 modules. The test
world contains one directory. Do not flatten imports or join alternative
files into one artificial program. A pending or incomplete probe never
promotes a rule. No compiler output is used to choose an interpretation.
"""
from collections import Counter
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent

LEAN = r'''
import P3GeneralReplayChecks
import Lean.Data.Json
namespace Production.Standard.General.Reference.Surface.Review
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)

-- A selected source reading and a finite execution are different
-- facts. Keep the same replay allowances as Compare. A failed replay
-- does not imply that the source was rejected or would diverge.
def route (fs : Files) : String × String := Id.run do
  if !modes.all (Tests.loaded fs) then return ("unprepared","open")
  let surface := (reader api requested host (input fs .build)).isSome
  match Compare.prior fs with
  | none => return ("probe-limit","open")
  | some .pending =>
    if !surface then return ("uncovered","open")
    return ("surface", if (Compare.fresh fs).isSome then "surface" else "no-result")
  | some previous =>
    if Compare.negative previous then
      if surface then return ("disagree","open")
      return (if previous == .earlier .missing then "uncovered/missing-dependency"
              else "uncovered/rejected-query","open")
    if !surface then
      match previous with
      | .earlier .calls | .earlier .package | .earlier .rows | .earlier .numbers =>
        return ("prior", if (Compare.priorReplay fs).isSome then "prior" else "no-result")
      | _ => return ("prior","no-adapter")
    match Compare.priorReplay fs, Compare.fresh fs with
    | some l,some r => return (if l = r then "agree" else "disagree","both")
    | _,_ => return ("uncompared","open")

-- Count sibling failures only when they can be checked in the same
-- unmodified environment. Names are diagnostic hints, never evidence
-- of a reading. JSON preserves any punctuation in an identifier.
def blocked (reason : String) (tried : Nat) (names : List String) :=
  reason ++ "\t" ++ (Lean.toJson (tried,names)).compress

-- Locate the first missing judgment. These checks cannot turn a miss
-- into success, and they do not claim a program is ill-formed.
def frontier (fs : Files) : String := Id.run do
  let i := input fs .build
  if i.entries.any (fun f => !f.name.endsWith ".thor") then return "mixed-language"
  let some files := Selection.sources host i | return "file-selection"
  if files.any (fun f => (fileParts (Origins.key f.original.dir f.original.name) f.body).isNone)
      then return "file-syntax"
  let modules := Opened.available (Packages.context host i)
  -- A file header also attaches and peels attributes. Separate a
  -- missing import from a declaration policy outside this reader.
  let some rows := files.mapM (fileHeaders modules) | do
    for f in files do
      let some (uses,_) := fileParts (Origins.key f.original.dir f.original.name) f.body
        | return "file-syntax"
      if (Surface.imports modules uses).isNone then return "import-scope"
    return "declaration-policy"
  let (procs,other) := rows.flatten.partition callable
  let some (cat,_,_) := Surface.Query.gather host procs other | return "package-declarations"
  let bad := procs.filter (fun row => (header {cat.types with source := row.raw, odinBounds := row.nativeBounds}
      row.opened row.weight row.terms).isNone)
  if !bad.isEmpty then
    return blocked "signatures" procs.length
      (bad.map fun row => (row.terms.head?.map Calls.Node.text).getD "?")
  if (declarations host i).isNone then return "declaration-scope"
  let some hs := table host i | return "constant-initialization"
  let some declared := callingConvention host.host hs | return "calling-convention"
  if (elaborate host i).isNone then
    -- An annotation can fail after *all* bodies have been read.
    -- Separate a missing projection from a concrete ownership cause.
    if Ownership.required declared then
      if let some ds := Surface.files declared then
        if policies declared ds && Resolved.Core.Helpers.check ds then
          let some env := Ownership.link declared ds | return "contract-link"
          for (_,spec) in env do
            match Contracts.verify env spec with
            | .error none => return "contract-incomplete"
            | .error (some _) => return "contract-effect"
            | .ok _ => continue
    let retained := declared.filter fun row => row.2.staged.isEmpty && row.2.variables.isEmpty
    let failed := retained.filterMap fun (name,h) =>
      if (declaration declared h).isNone then some name else none
    if failed.isEmpty then return "body-or-instance"
    return blocked "body-or-instance" retained.length failed
  return "formation"

-- Explain the diagnostic boundary independently of route and replay.
-- A procedure can be inspected at top-level statement boundaries
-- without changing its declaration table or renumbering any token.
-- A truncated prefix is never used to justify a successful reading.
def afterPrefix (hs : Table) (h : Header) : Option Site := do
  guard (!h.head.pureFn)
  for n in (List.range (h.body.length+1)).reverse do
    if n > 0 && !h.body[n-1]?.any (·.text == ";") then continue
    let next := ((h.body.drop n).dropWhile (·.text == ";")).takeWhile (·.text != ";")
    if next.isEmpty then continue
    if (declaration hs {h with body := h.body.take n}).isSome then
      return ← Calls.region next
  none

def located (kind : String) (ts : Terms) : Option (String × Site) :=
  (Calls.region ts).map (kind,·)

def anchors (fs : Files) (detail : String) : List (String × Site) := Id.run do
  let i := input fs .build
  let some units := Selection.sources host i | return []
  let modules := Opened.available (Packages.context host i)
  if detail == "uncovered/import-scope" then
    return units.flatMap fun unit =>
      let file := Origins.key unit.original.dir unit.original.name
      match fileParts file unit.body with
      | none => []
      | some (imports,_) => imports.filterMap fun ts =>
        if (Surface.imports modules [ts]).isNone then located "import" ts else none
  if detail == "uncovered/declaration-policy" then
    return units.flatMap fun unit => Id.run do
      if (fileHeaders modules unit).isSome then return []
      let file := Origins.key unit.original.dir unit.original.name
      let some (uses,decls,native) := fileParts file unit.body | return []
      let some (opened,_) := Surface.imports modules uses | return []
      return decls.filterMap fun ts => do
        guard (ts.head?.any (·.text == "@"))
        guard ((fileDeclaration opened unit native ts).isNone)
        if let some (attrs,body) := Attributes.peel ts {} then
          -- A valid outer attribute must not be blamed for a policy
          -- failure in a declaration nested inside its body.
          guard ((annotatedProcedure ts).isNone ||
            (attrs.policy.free.isSome && !Notices.procBody body))
          located "attribute" (ts.take (ts.length - body.length))
        else located "attribute" (ts.take 2)
  let some rows := units.mapM (fileHeaders modules) | return []
  let (procs,other) := rows.flatten.partition callable
  if detail == "uncovered/package-declarations" then
    let some (_,rest) := resolveTypes other.length {} other | return []
    return rest.filterMap fun row =>
      if (demand row).isNone then located "declaration" row.terms else none
  if detail.startsWith "uncovered/signatures" then
    let some (cat,_,_) := Surface.Query.gather host procs other | return []
    return procs.filterMap fun row =>
      if (header {cat.types with source := row.raw, odinBounds := row.nativeBounds} row.opened row.weight row.terms).isNone then
        located "signature" row.terms.dropLast
      else none
  if !detail.startsWith "uncovered/body-or-instance" then return []
  let some hs := table host i | return []
  let some declared := callingConvention host.host hs | return []
  return declared.filterMap fun (_,h) => do
    guard (h.staged.isEmpty && h.variables.isEmpty && (declaration declared h).isNone)
    if let some site := afterPrefix declared h then return ("after-prefix",site)
    located "body" h.body

def scanPackages : IO Unit := do
  let inputHandle ← IO.FS.Handle.mk "packages.jsonl" .read
  let mut index := 0
  repeat
    let line ← inputHandle.getLine
    if line.isEmpty then break
    let .ok data := Lean.Json.parse line | throw (IO.userError "invalid package")
    let .ok (files,sample) := Lean.fromJson? (α := Files × Option (List String)) data
      | throw (IO.userError "invalid files")
    if let some lines := sample then
      if !Compare.same (Compare.fresh files) (some (Tests.printed lines)) then
        throw (IO.userError "source observation mismatch")
    let (status,observation) := route files
    -- Keep the older observation even when the general reader stops.
    -- Explain the latter independently, using the very same input.
    let gap := status == "uncovered" || status == "prior"
    let detail := if gap then "uncovered/" ++ frontier files else status
    let sites := if gap then anchors files detail else []
    let row := #[Lean.toJson index, Lean.toJson (if status == "prior" then status else detail),
                 Lean.toJson observation]
    let row := if status == "prior" then row.push (Lean.Json.mkObj
        [("stop",Lean.toJson detail),("sites",Lean.toJson sites)])
      else if sites.isEmpty then row else row.push (Lean.toJson sites)
    IO.println (Lean.Json.arr row).compress
    index := index + 1

#eval scanPackages
'''


def collect(root):
    packages, skipped = {}, {}
    for entry in sorted(root.iterdir()):
        if not entry.is_dir():
            skipped[entry.name] = 'standalone file'
        elif any(p.is_dir() for p in entry.iterdir()):
            skipped[entry.name] = 'nested package'
        # A flat fixture can also designate a single suffixed entry point.
        # Multiple alternatives without a main.thor stay separate.
        elif not (entry / 'main.thor').is_file() and len(list(entry.glob('main_*.thor'))) != 1:
            skipped[entry.name] = 'separate test inputs'
        else:
            packages[entry.name] = [
                (p.name, p.read_bytes().decode('utf-8')) for p in sorted(entry.iterdir())
                if p.suffix in ('.thor', '.odin')]
    return packages, skipped


def collect_examples(root):
    """Use original package names, preserving bytes and sibling order."""
    packages, skipped = {}, {}
    for entry in sorted(root.iterdir()):
        if not entry.is_dir() or entry.name.startswith('.'):
            continue
        # Do not fold generated Odin, a separate package or target-specific
        # configuration into a single-directory source snapshot.
        extra_sources = False
        for directory, children, files in os.walk(entry):
            children[:] = [name for name in children if not name.startswith('.')]
            if Path(directory) != entry and any(name.endswith(('.thor', '.odin')) for name in files):
                extra_sources = True
                break
        if extra_sources:
            skipped[entry.name] = 'nested package'
        elif (entry / 'thor.toml').exists():
            skipped[entry.name] = 'project configuration'
        else:
            files = [(p.name, p.read_bytes().decode('utf-8')) for p in sorted(entry.iterdir())
                     if not p.name.startswith('.') and p.suffix in ('.thor', '.odin') and p.is_file()]
            if files:
                packages[entry.name] = files
            else:
                skipped[entry.name] = 'no source files'
    return packages, skipped


def summarize(packages, skipped, answers):
    if not packages or len(answers) != len(packages):
        raise ValueError("Incomplete source comparison")
    routes, stops, blocked = {}, {}, {}
    for name, row in zip(packages, answers):
        status, detail, raw = row.partition('\t')
        state, sep, reason = status.partition('/')
        if detail:
            if state != 'uncovered' or reason not in ('signatures', 'body-or-instance'):
                raise ValueError(f'Unexpected declaration evidence for {name}')
            data = json.loads(raw)
            if (not isinstance(data, list) or len(data) != 2 or type(data[0]) is not int
                    or not isinstance(data[1], list) or not 0 < len(data[1]) <= data[0]
                    or any(not isinstance(x, str) or not x for x in data[1])):
                raise ValueError(f'Invalid declaration evidence for {name}')
            blocked[name] = {'checked': data[0], 'missing': data[1]}
        if sep:
            if state != 'uncovered' or reason not in {
                    'mixed-language', 'file-selection', 'file-syntax', 'import-scope', 'declaration-policy', 'package-declarations',
                    'signatures', 'declaration-scope', 'constant-initialization', 'calling-convention', 'body-or-instance',
                    'contract-link', 'contract-incomplete', 'contract-effect',
                    'formation', 'missing-dependency', 'rejected-query'}:
                raise ValueError(f'Unexpected stop for {name} ({row})')
            stops[name] = reason
        routes[name] = state
    for name, status in routes.items():
        if status not in {'surface', 'prior', 'agree', 'uncovered', 'uncompared',
                          'probe-limit', 'unprepared'}:
            raise ValueError(f'Unexpected source comparison for {name} ({status})')
    return dict(production_credit=False, counts=dict(Counter(routes.values())),
                routes=routes, skipped=skipped, stops=stops,
                blocked_declarations=blocked, by_stop=dict(Counter(stops.values())))


def locate_inputs(files, reason, sites):
    """Check original byte offsets before publishing any diagnostic hint."""
    kinds = {'import-scope': {'import'}, 'package-declarations': {'declaration'},
             'declaration-policy': {'attribute'},
             'signatures': {'signature'}, 'body-or-instance': {'body', 'after-prefix'}}
    if not isinstance(sites, list) or not sites or reason not in kinds:
        raise ValueError('Unexpected source anchors')
    inputs = {'/p/' + name: text.encode('utf-8') for name, text in files}
    if len(inputs) != len(files):
        raise ValueError('Ambiguous source file')
    result = []
    for row in sites:
        if not (isinstance(row, list) and len(row) == 2 and isinstance(row[0], str)
                and row[0] in kinds[reason] and isinstance(row[1], list) and len(row[1]) == 2):
            raise ValueError('Invalid source anchor')
        kind, (path, offsets) = row
        if not (isinstance(path, str) and path in inputs and isinstance(offsets, list)
                and len(offsets) == 2 and all(type(i) is int for i in offsets)
                and 0 <= offsets[0] < offsets[1] <= len(inputs[path])):
            raise ValueError('Invalid source range')
        start, end = offsets
        raw = inputs[path]
        snippet = raw[start:end].decode('utf-8')
        result.append(dict(kind=kind, file=path[3:], offset=start, end_offset=end,
                           line=raw.count(b'\n', 0, start) + 1, first_line=snippet.split('\n')[0].rstrip('\r')))
    return result


def summarize_probes(packages, skipped, answers):
    """Tie every observation to its request. A selection alone is not a replay."""
    allowed = {
        'agree': {'both'},
        'prior': {'prior', 'no-adapter', 'no-result'},
        'surface': {'surface', 'no-result'},
        'uncovered': {'open'}, 'unprepared': {'open'},
        'uncompared': {'open'}, 'probe-limit': {'open'},
    }
    routes, observations, sites = [], {}, {}
    for i, line in enumerate(answers):
        record = json.loads(line)
        if (not isinstance(record, list) or len(record) not in (3, 4) or type(record[0]) is not int
                or record[0] != i or not all(isinstance(x, str) for x in record[1:3])):
            raise ValueError('Invalid or out-of-order probe result')
        routes.append(record[1])
        observations[i] = record[2]
        if len(record) == 4:
            sites[i] = record[3]
    report = summarize(packages, skipped, routes)
    checked = {}
    report["source_hints"] = {}
    prior = dict(stops={}, blocked_declarations={}, source_hints={})
    for i, (name, state) in enumerate(report['routes'].items()):
        if observations[i] not in allowed[state]:
            raise ValueError(f'Inconsistent observation for {name}')
        checked[name] = observations[i]
        if i in sites and state == 'prior':
            hint = sites[i]
            if (not isinstance(hint, dict) or set(hint) != {'stop', 'sites'}
                    or not isinstance(hint['stop'], str) or not isinstance(hint['sites'], list)):
                raise ValueError(f'Invalid prior-only explanation for {name}')
            gap = summarize({name: packages[name]}, {}, [hint['stop']])
            reason = gap['stops'].get(name)
            if reason in (None, 'missing-dependency', 'rejected-query'):
                raise ValueError(f'Invalid general reader stop for {name}')
            prior['stops'][name] = reason
            prior['blocked_declarations'].update(gap['blocked_declarations'])
            if hint['sites']:
                prior['source_hints'][name] = locate_inputs(packages[name], reason, hint['sites'])
        elif i in sites:
            report['source_hints'][name] = locate_inputs(packages[name], report['stops'].get(name), sites[i])
    prior['by_stop'] = dict(Counter(prior['stops'].values()))
    report['prior_only'] = prior
    report['observations'] = checked
    report['observation_counts'] = dict(Counter(checked.values()))
    return report


def request_lines(packages, samples):
    missing = set(samples) - set(packages)
    if missing:
        raise ValueError(f'Missing observation inputs {sorted(missing)}')
    return ''.join(json.dumps([row, samples.get(name)], ensure_ascii=False) + '\n'
                   for name, row in packages.items())


def probe(packages, skipped, samples=None):
    samples = samples or {}
    rows = request_lines(packages, samples)
    with tempfile.TemporaryDirectory(prefix='thor-source-') as directory:
        probe = Path(directory) / 'SourceAudit.lean'
        probe.write_text(LEAN, encoding='utf-8')
        (probe.parent / 'packages.jsonl').write_text(rows, encoding='utf-8')
        result = subprocess.run(['lean', '-DwarningAsError=true', str(probe)],
                                text=True, encoding='utf-8',
                                capture_output=True, cwd=directory, timeout=180)
        if result.returncode:
            raise RuntimeError(result.stdout + result.stderr)
    summary = summarize_probes(packages, skipped, result.stdout.splitlines())
    if len(summary['stops']) != summary['counts'].get('uncovered', 0):
        raise ValueError('Missing source stop')
    if len(summary['prior_only']['stops']) != summary['counts'].get('prior', 0):
        raise ValueError('Missing prior-only source stop')
    summary['compared_output'] = sorted(samples)
    return summary


def audit(root=HERE / 'fixtures'):
    result = probe(*collect(root))
    result['bundled'] = probe(*collect_examples(HERE.parents[1] / 'examples'),
                              samples={'no_alloc': [],
                                       'switch-results': ['Multiple switch results and assignment skipping passed.'],
                                       'scoped_owners': ['[1, 2, 3] [2, 4, 6] [0, 1, 4, 9, 16]'],
                                       'string-repetition': ['aaa aaab aaaaaaaaaaaaz hi!hi! ---'],
                                       'comptime_modes': ['49 49 49 49 9 16'],
                                       'implicit_returns': ['20 24 28'],
                                       'pure_calls': ['Transitive fn/proc calls passed at compile time and runtime.'],
                                       'extrema': ['Spread min/max examples passed.'],
                                       'imports': ['wildcard: [3, 5, 8]', 'a local variable',
                                                   'selected: [2, 4, 6]'],
                                       'switch_comparisons': [
                                           '-5 negative', '0 zero through ten', '10 zero through ten',
                                           '12 above ten, except twenty', '20 twenty', 'large', 'matched'],
                                       'big_numbers': [
                                           'Integer: 123456789012345678901234567890123456789012345678901234567890',
                                           'Exact decimal: 1000000000000000000000000000000000000001/10000000000000000000000000000000000000000',
                                           'Zero Integer: 0',
                                           'Zero Rational: 0/1',
                                           'Fraction: 22/13',
                                           'Repeating: 1/6',
                                           'Original numerator: 22',
                                           'Original denominator: 13',
                                           'Replaced fraction: 1/2',
                                           'Anonymous component: 7',
                                           'Independent copy: 10',
                                           'Swapped a: 10',
                                           'Swapped b: 20',
                                           'Returned copy: 10',
                                           'Local return: 123',
                                           'Direct member copy: 42',
                                           'All Integer/Rational stage-two examples passed.'],
                                       'big_comptime': [
                                           '22 to the twentieth power: 705429498686404044207947776',
                                           'Compile-time arbitrary-precision checks passed'],
                                       'big_runtime': [
                                           'Integer: 123456789012345678901234567890123456789012345678901234567890',
                                           'Zero: 0/1',
                                           'Finite: 1/10',
                                           'Repeating: 1/6',
                                           'Normalized: -3/4',
                                           'Updated: 22/13',
                                           'Independent copy: -3/4',
                                           'Numerator: 22',
                                           'Denominator: 13',
                                           'All big-number runtime examples passed.'],
                                       'big_operators': [
                                           'Exact product: 15241578753238836750495351562536198787501905199875019052100',
                                           'Updated a: 50',
                                           'Independent b: 11',
                                           '-7 / 3: -2',
                                           '-7 % 3: -1',
                                           '-7 %% 3: 2',
                                           '7 %% -3: -2',
                                           'Complement: -6',
                                           'Arithmetic shift: -4',
                                           'Xor: 6',
                                           'Power: 1606938044258990275541962092341162602522202993782792835301376',
                                           '1/3 + 1/4: 7/12',
                                           'Exact remainder: 1/3',
                                           'Negative power: 27/8',
                                           'Generic Integer: 5',
                                           'Explicit conversion: 5',
                                           'All big-number runtime operator examples passed.'],
                                       'pure_callbacks': ['compile time: 49', 'runtime square: 64',
                                                          'runtime triple: 24']})
    return result


if __name__ == '__main__':
    print(json.dumps(audit(), indent=2, sort_keys=True))
