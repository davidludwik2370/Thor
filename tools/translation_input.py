"""Tie the closed evaluation grammars to real inputs by kernel reduction.

Only byte lists enter Lean. Finding a generated nonce here is optional
witness production. Both its syntax and every use are checked in Lean.
"""
import hashlib
import os
from pathlib import Path
import platform
import re
import shutil

if __package__:
    from .translation_artifacts import MODES, PROFILES, Target
    from .translation_sites import Mismatch, Outside, match, require
else:
    from translation_artifacts import MODES, PROFILES, Target
    from translation_sites import Mismatch, Outside, match, require


def byte_literal(data, declarations):
    """Keep large byte lists below Lean's declaration recursion budget."""
    if len(data) <= 4096:
        return str(list(data))
    # Splitting only the syntax still lets Lean fold the entire literal
    # into one declaration. Give each part its own type-checked definition.
    parts = []
    for i in range(0, len(data), 1024):
        name = f'inputBytes{len(declarations)}'
        declarations.append(f'def {name} : List Nat := {list(data[i:i+1024])}\n')
        parts.append(name)
    return '(List.flatten [' + ','.join(parts) + '])'


def definitions(source, target, path):
    declarations = []
    src = byte_literal(source, declarations)
    dst = byte_literal(target, declarations)
    salt = re.findall(rb'(?m)^import __thor_([a-f0-9]{12})_(?:meta|sequence|numeric|scoped|format|big|comprehension) "', target)
    if not salt:
        salt = re.findall(rb'(?m)^__thor_([0-9a-f]{12})_switch_[0-9]+_[0-9]+ :: proc ', target)
    return (
        'import ThorInput\nopen ThorInput\n'
        # Same input literal depth as package replay for generated fn validators.
        'set_option maxRecDepth 16384\nset_option maxHeartbeats 4000000\n'
        f'{"".join(declarations)}'
        f'def src : Bytes := {src}\n'
        f'def dst : Bytes := {dst}\n'
        f'def filePath : Bytes := {list(bytes(path))}\n'
        f'def salt : Bytes := {list(salt[-1]) if salt else []}\n'
    )


def call_hints(target, *, package_lifts=False):
    """Propose reserved names, diagnostic labels and the optional intrinsic import."""
    pre = rb'__thor_[0-9a-f]{12}_'
    imports = str(bool(re.search(rb'(?m)^import ' + pre + rb'meta "', target))).lower()
    lifts = re.findall(rb'(?m)^__thor_([0-9a-f]{12})_default_([0-9a-f]{16}) :: proc', target)
    # Only the multi-file projection may propose a distinct package prefix.
    # Lean reconstructs every definition and use with this one spelling.
    lift_salt = str(list(lifts[0][0])) if package_lifts and lifts else 's'
    markers = re.findall(pre + rb'pure_type_site_([0-9]{1,10})_([0-9]{1,10})\]', target)
    helpers = re.findall(rb'(?m)^' + pre + rb'result_call_([0-9]{1,10}) :: proc', target)
    scopes = re.findall(pre + rb'scope_allocator_([0-9]{1,10})_value := context[.]allocator;', target)
    root = Path(os.environ.get('THOR_ROOT', Path(__file__).resolve().parents[1])).resolve()
    return (
        f'def scopeNumbers : List Nat := {[int(i) for i in scopes]}\n'
        f'def runtimeRoot : List Nat := {list(bytes(root))}\n'
        f'def callHints (s : List Nat) : ThorCallInput.Hints := ⟨s, {imports}, {[list(x) for _, x in lifts]}, {lift_salt}, '
        f'{[(int(a), int(b)) for a, b in markers]}, {[int(i) for i in helpers]}⟩\n'
    )


def run_context(mode, profile, target, tools=()):
    """Only enumerated options and byte arrays enter the phase model."""
    require(mode in MODES and profile in PROFILES, 'unknown computation settings')
    machine = list((target.system + '/' + target.arch).encode('ascii'))
    flags = [list(s.encode('ascii')) for s in PROFILES[profile]]
    return (f'def runEnv : ThorReuse.Env := ⟨.{mode}, {str(profile == "debug").lower()}, '
            f'{machine}, {machine}, {flags}, {[list(t) for t in tools]}, 1⟩\n')


def run_hint(target):
    m = re.search(rb'(?m)^__thor_[0-9a-f]{12}_run_value_([0-9a-f]{12})_[0-9]+_', target)
    return list(m[1]) if m else []


def tool_ids(compiler):
    # Snapshots identify the tools used by the driver. The mathematical
    # result is derived independently, even for a wrapper or an SDK overlay.
    root = Path(os.environ.get('THOR_ROOT', Path(__file__).resolve().parents[1]))
    local = root/'odin'/('odin.exe' if os.name == 'nt' else 'odin')
    odin = shutil.which(os.environ.get('THOR_ODIN') or (str(local) if local.is_file() else 'odin'))
    paths = [compiler.resolve()] + ([Path(odin).resolve()] if odin else [])
    return tuple(hashlib.sha256(p.read_bytes()).digest() for p in paths)


OWNERS = """
def ownerHints (s : List Nat) : ThorOwnerInput.Hints := ⟨s,scopeNumbers,(callHints s).sites⟩
"""


STRUCTURED = OWNERS + """
def nonce : Bytes := if salt.isEmpty then List.replicate 12 48 else salt
def calls : ThorCallInput.Input := ⟨src,filePath,runtimeRoot,callHints nonce⟩
def runHints : ThorRunOutput.Hints := ⟨nonce,runName⟩
def serviceResult :=
  if (ThorServiceInput.derive src).isNone then "outside"
  else if ThorServiceInput.accepts src dst filePath nonce then "services" else "service-difference"
def runResult :=
  if !(ThorRunInput.read src filePath).any (ThorRunInput.supported runEnv) then serviceResult
  else if ThorRunInput.accepts runEnv src filePath dst runHints then "comptime" else "run-difference"
def staticResult :=
  if (ThorStaticInput.derive src).isNone then runResult
  else if ThorStaticInput.accepts src dst nonce then "contracts" else "contract-difference"
def ownerResult :=
  if (ThorOwnerInput.derive src).isNone then staticResult
  else if ThorOwnerInput.accepts src dst (ownerHints nonce) then "owners" else "owner-difference"
def callResult :=
  if !ThorCallInput.supported src then ownerResult
  else if ThorCallInput.accepts calls dst then "calls" else "call-difference"
def structuredResult :=
  if (ThorStructured.read src (List.replicate 12 48)).isNone then callResult
  else if ThorStructured.accepts src dst nonce then "structured" else "changed"
"""

CLASSIFY = """
#eval IO.println <| if (derive false src).isNone then {fallback}
      else if accepts src dst then "direct"
      else if generated src dst filePath salt then "generated"
      else if ((derive false src).bind (image src filePath (List.replicate 12 48))).isSome ||
              (derive false src).any (fun ps => ps.all directOnly) then "different"
      else "unsupported"
"""

PROOFS = {
    'direct': ('accepts src dst', 'ThorInput.paired'),
    'generated': ('generated src dst filePath salt', 'ThorInput.reconstructed'),
}


EVALUATION_MODELS = (
    'ThorInput', 'ThorOrigins', 'ThorPackage', 'ThorLower', 'VetAccess', 'VetSource',
    'VetOwnership', 'VetGenerations', 'ThorSemantics', 'ThorTranslation', 'ThorExpr',
    'ThorSets', 'ThorControl', 'ThorStorage', 'ThorResolve', 'ThorPhase', 'ThorAccounting',
    'ThorCore', 'ThorProgram', 'ThorHeap', 'ThorEvaluation',
    'ThorValues', 'ThorTree', 'ThorSteps', 'ThorStructured',
    'ThorCalls', 'ThorFrames', 'ThorCallParse', 'ThorCallInput',
    'ThorLive', 'ThorHandoff', 'ThorLifetime', 'ThorUnwind', 'ThorOwnerParse', 'ThorOwnerInput',
    'VetWorkers', 'VetTickets', 'ThorDuties', 'ThorChecks', 'ThorStatic', 'ThorStaticParse',
    'ThorCaller', 'ThorStaticInput', 'VetStorage', 'VetFn', 'ThorCheckedFn',
    'ThorEval', 'ThorCompute', 'ThorPayload', 'ThorFresh', 'ThorReuse',
    'ThorRunParse', 'ThorRunOutput', 'ThorRunInput', 'ThorRunPackage',
    'ThorServices', 'ThorServiceInput',
)


# Load the expression proof only for helper candidates.
# The normal compiler never starts Lean.
EXPRESSION_MODELS = (
    'ThorExprPlan', 'ThorExprScope', 'ThorExprCapture', 'ThorExprNative', 'ThorExprEmission',
    'ThorIndexProgram', 'ThorIndexPlan', 'ThorIndex', 'ThorIndexBytes', 'ThorIndexDecode',
    'ThorIndexBridge', 'ThorIndexExpressions', 'ThorExprComposition', 'ThorExprReplay',
)


def expressions(lean, script):
    # kernel() supplies a private directory for this invocation. Share its
    # existing dependencies and compile each additional module only once.
    for name in EXPRESSION_MODELS:
        obj = script.parent / (name + '.olean')
        if not obj.exists():
            lean('-o', str(obj), f'proofs/{name}.lean')


def replay(source, target, path, lean, script, *, evaluation=False, mode='normal', profile='checked', tools=()):
    preamble = definitions(source, target, path)
    if evaluation:
        preamble = ('import ThorStaticInput\nimport ThorRunInput\nimport ThorServiceInput\n' + preamble + call_hints(target)
                    + run_context(mode, profile, Target.host(path), tools)
                    + f'def runName : ThorInput.Bytes := {run_hint(target)}\n' + STRUCTURED)
    classifier = CLASSIFY.format(fallback='structuredResult' if evaluation else '"outside"')
    script.write_text(preamble + classifier, encoding='utf8')
    kind = lean(str(script)).strip()
    # Recheck old helper candidates too. The original flat reader can
    # place a branch-local helper in the enclosing procedure by mistake.
    if evaluation and kind in ('unsupported', 'different', 'generated') and profile == 'checked':
        expressions(lean, script)
        # Recompute the namespace from the input path. A target with all of
        # its helpers consistently renamed must still fail this comparison.
        nonce = hashlib.sha256(bytes(path)).hexdigest()[:12]
        extended_preamble = ('import ThorExprReplay\n' + definitions(source, target, path)
                    + f'def expected : Bytes := {list(nonce.encode())}\n')
        script.write_text(extended_preamble + '''
#eval IO.println <| match ThorExprReplay.produce src filePath expected with
  | none => "unsupported"
  | some out => if out == dst then "expressions" else "different"
''', encoding='utf8')
        extended = lean(str(script)).strip()
        if extended == 'different':
            kind = extended
        elif extended == 'expressions' and kind != 'generated':
            kind = extended
            preamble = extended_preamble
    if kind == 'outside':
        raise Outside('source is outside the closed place, structured control, scalar call, ownership, contract, compile-time or service grammar' if evaluation else
                      'source is outside the closed place grammar')
    if kind == 'unsupported':
        raise Outside('computed access needs a further target production')
    if kind == 'service-difference':
        raise Mismatch('generated service, captures, layout, value, cleanup or imports differ')
    if kind == 'run-difference':
        raise Mismatch('compile-time result, selected arm, evaluation policy or materialization differs')
    if kind == 'contract-difference':
        raise Mismatch('Odin contract erasure, body, caller or worker operations differ')
    if kind == 'owner-difference':
        raise Mismatch('Odin storage, returned owner, scratch scope or cleanup differs')
    if kind == 'call-difference':
        raise Mismatch('Odin call, specialization, callback, result or generated helper differs')
    if kind == 'changed':
        raise Mismatch('structured Odin output differs from the derived expression, control or helper bytes')
    if kind == 'different':
        raise Mismatch('emitted operands, bindings, helper or source locations differ')
    if evaluation and kind == 'services':
        goal, claim = 'ThorServiceInput.accepts src dst filePath nonce', 'ThorServiceInput.checked'
    elif evaluation and kind == 'comptime':
        goal, claim = 'ThorRunInput.accepts runEnv src filePath dst runHints', 'ThorRunInput.checked'
    elif evaluation and kind == 'contracts':
        goal, claim = 'ThorStaticInput.accepts src dst nonce', 'ThorStaticInput.checked'
    elif evaluation and kind == 'owners':
        goal, claim = 'ThorOwnerInput.accepts src dst (ownerHints nonce)', 'ThorOwnerInput.checked'
    elif evaluation and kind == 'calls':
        goal, claim = 'ThorCallInput.accepts calls dst', 'ThorCallInput.checked'
    elif evaluation and kind == 'structured':
        goal, claim = 'ThorStructured.accepts src dst nonce', 'ThorStructured.checked'
    elif evaluation and kind == 'expressions':
        goal, claim = 'ThorExprReplay.accepts src dst filePath expected', 'ThorExprReplay.checked'
    elif kind in PROOFS:
        goal, claim = PROOFS[kind]
        if evaluation:
            claim = 'ThorEvaluation.' + kind
    else:
        raise RuntimeError('unrecognized input checker response')
    # Tie each reached clone obligation to the exact admitted file and input.
    extra = ''
    if kind == 'owners':
        preamble = 'import ThorCheckedFn\n' + preamble
        extra = 'example := ThorCheckedFn.same_input admitted\n'
    # The classification is never used as proof.
    script.write_text(preamble + f'theorem admitted : {goal} = true := by decide +kernel\n'
                      f'example := {claim} admitted\n' + extra, encoding='utf8')
    lean(str(script))
    metadata = {}
    if kind == 'services':
        if __package__:
            from .translation_interfaces import service_manifest
        else:
            from translation_interfaces import service_manifest
        metadata['interfaces'] = service_manifest(source, target, mode)
    return dict(theorem=claim, production=kind, **metadata,
                source_sha256=hashlib.sha256(source).hexdigest(),
                odin_sha256=hashlib.sha256(target).hexdigest())


def verify(args, extract, kernel):
    evaluation = getattr(args, 'evaluation', False)
    require(not any((args.certificate, args.structure, args.artifacts, args.program,
                     args.profile and not evaluation, args.target)),
            'choose one input verification scope')
    if evaluation:
        require(platform.machine().lower() in ('arm64', 'aarch64', 'x86_64', 'amd64', 'riscv64'),
                'evaluation requires a supported 64-bit host int')
    if args.file.is_dir():
        if __package__:
            from . import translation_package
        else:
            import translation_package
        return translation_package.verify(args, kernel)
    path = args.file.resolve()
    require(path.suffix == '.thor' and path.is_file(),
            'operand replay takes a single .thor file')
    require(not args.odin or args.odin.is_file(), 'expected a single Odin candidate')
    options = dict(emission_flags=PROFILES[args.profile]) if args.profile else {}
    tools = tool_ids(args.compiler) if evaluation else ()
    unit = extract(args.compiler.resolve(), path, args.odin, mode=args.comptime, **options)
    source, target = unit.raw.encode(), unit.odin.encode()
    with kernel(EVALUATION_MODELS if evaluation else ('ThorInput',)) as (lean, script):
        result = replay(source, target, path, lean, script, evaluation=evaluation, mode=args.comptime,
                        profile=args.profile or 'checked', tools=tools)
    if result['production'] == 'comptime':
        match(tool_ids(args.compiler) == tools, 'compiler changed during replay')
        result.update(comptime=args.comptime, tools=[x.hex() for x in tools])
    match(path.read_bytes() == source and args.file.resolve() == path, 'source changed during replay')
    if args.odin:
        match(args.odin.read_bytes() == target, 'Odin candidate changed during replay')
    return result
