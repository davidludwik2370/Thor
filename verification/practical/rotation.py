"""Deterministic inputs and grammar-preserving reductions for hardening stage 8."""
from dataclasses import asdict, dataclass, replace

from tools.translation_gate import digest, fingerprint, require
from . import composition_run as controls, compositions as gen, execution_compare as ex
from . import memory_mixed as mixed, programs as p

VERSION = 1
WIDTH = len(gen.MATRIX)
BLOCK = WIDTH // len(gen.AXES['results'])
MAX_CYCLE = 2**32 // WIDTH - 2
PROFILES = ('checked', 'no-assert', 'unchecked', 'release', 'debug')
BUDGET = 40
# Different assignments, result shapes and callbacks on both sides of a transfer.
FIXED = (0, 63, 77, 114, 159)
FIXED_MEMORY = mixed.DEFAULT_SEED


@dataclass(frozen=True)
class Trial:
    name: str
    profile: str = 'checked'
    cases: tuple = ()
    reason: str = ''
    scenario: mixed.Scenario = None
    entry: int = 0
    vet: bool = False

    @property
    def family(self):
        if self.scenario:
            return 'fn' if self.entry == 2 else 'proc'
        return 'diagnostic' if self.reason else 'runtime'

    @property
    def command(self):
        if self.scenario:
            return 'vet' if self.vet else 'transpile'
        return 'check' if self.reason else 'run'

    def prepare(self):
        """Recompute expectations even after shrinking. No stored source is executed."""
        if self.scenario:
            program = self.scenario.entries()[self.entry]
            require(program.checked == (self.entry == 2) and (self.vet or program.checked)
                    and not any(x.outstanding for x in program.paths), 'invalid memory plan')
            return program.source, [asdict(x) for x in program.paths]
        predictions = ex.predictions(self.cases, runtime=True)
        if not self.reason:
            return gen.source(self.cases, compare_runtime=True), list(predictions)
        case, = self.cases
        bad = controls.excluded(case, self.reason)
        src = gen.source([bad], control=self.reason)
        return src, controls.diagnostic(case, self.reason, src)

    def identity(self):
        source, expected = self.prepare()
        seeds = ([self.scenario.seed, self.scenario.number] if self.scenario else
                 [c.seed for c in self.cases])
        return dict(name=self.name, seeds=seeds, family=self.family, command=self.command,
                    profile=self.profile, reason=self.reason, source=digest(source.encode()),
                    oracle=fingerprint(expected))


def memory_trials(label, scenario):
    for index, cmd in ((0,'vet'), (1,'vet'), (2,'transpile'), (2,'vet')):
        yield Trial(f'{label}/memory/{scenario.number}/{index}/{cmd}', scenario=scenario,
                    entry=index, vet=cmd == 'vet')


def plan(cycle, size):
    """A run number selects a disjoint block of composite seeds. Repeats are exact."""
    require(type(cycle) is int and 0 <= cycle <= MAX_CYCLE, 'invalid cycle')
    require(size in ('fast','release'), 'invalid sample size')
    full = size == 'release'
    base = (cycle+1)*WIDTH
    cases = tuple(map(gen.generate, FIXED))
    yield Trial('fixed/results', cases=cases)
    yield Trial('fixed/diagnostic', cases=cases[-1:], reason='released-result')
    for scenario in mixed.scenarios(4, FIXED_MEMORY):
        yield from memory_trials('fixed', scenario)
    # Spread short runs across every layout. Each 32 cycles visit every
    # within-layout configuration. Full runs check the entire product.
    variants = tuple(gen.generate(base+i) for i in (range(WIDTH) if full else
                     (j*BLOCK+(cycle+j)%BLOCK for j in range(len(FIXED)))))
    for i in range(0, len(variants), ex.GROUP):
        profile = PROFILES[(cycle + i//ex.GROUP) % len(PROFILES)]
        yield Trial(f'rotating/results/{i}', profile, variants[i:i+ex.GROUP])
    reasons = gen.CONTROLS if full else (gen.CONTROLS[cycle % len(gen.CONTROLS)],)
    for j, reason in enumerate(reasons):
        eligible = [c for c in variants if reason in gen.controls(c)]
        selected = eligible[(cycle+j) % len(eligible)]
        yield Trial('rotating/'+reason, cases=(selected,), reason=reason)
    for scenario in mixed.scenarios(96 if full else 12, base):
        yield from memory_trials('rotating', scenario)


def smaller_expr(expr):
    # Keep the static result type. Execution.check also enforces index and
    # evaluation-context restrictions on every surviving path.
    if expr.op not in p.OPS:
        return
    out, params = p.OPS[expr.op]
    if out == p.INT:
        yield 'zero', p.num(0)
    for i, child in enumerate(expr.args):
        if params[i] == out:
            yield f'child{i}', child
        for change, value in smaller_expr(child):
            yield f'arg{i}/{change}', replace(expr, args=expr.args[:i]+(value,)+expr.args[i+1:])


def smaller_block(block):
    for i, stmt in enumerate(block):
        left, right = block[:i], block[i+1:]
        if stmt.op in ('note','observe','if','block'):
            yield f'drop{i}', left+right
        if stmt.op == 'block':
            yield f'flatten{i}', left+stmt.body+right
        if stmt.body:
            for op, body in smaller_block(stmt.body):
                yield f'body{i}/{op}', left+(replace(stmt,body=body),)+right
        if stmt.expr:
            for op, value in smaller_expr(stmt.expr):
                yield f'expr{i}/{op}', left+(replace(stmt,expr=value),)+right


def proposals(trial):
    if trial.scenario:
        actions = trial.scenario.actions
        for i in range(len(actions)):
            seq = actions[:i]+actions[i+1:]
            yield f'action{i}', replace(trial,scenario=replace(trial.scenario,actions=seq))
        return
    if len(trial.cases) > 1:
        # Try isolating a single seed before deleting individual neighbors.
        for case in trial.cases:
            yield f'only{case.seed}', replace(trial,cases=(case,))
        for i,case in enumerate(trial.cases):
            yield f'omit{case.seed}', replace(trial,cases=trial.cases[:i]+trial.cases[i+1:])
    for i, case in enumerate(trial.cases):
        def update(new):
            return replace(trial,cases=trial.cases[:i]+(new,)+trial.cases[i+1:])
        for op, body in smaller_block(case.observer):
            yield f'{case.seed}/{op}', update(replace(case, observer=body))
        for j, arm in enumerate(case.producer):
            for op, mark in smaller_expr(arm.mark):
                arms = list(case.producer)
                arms[j] = replace(arm, mark=mark)
                yield f'{case.seed}/mark{j}/{op}', update(replace(case,producer=tuple(arms)))


def valid_reductions(trial):
    old, expected = trial.prepare()
    seen = set()
    for op, candidate in proposals(trial):
        try:
            src, oracle = candidate.prepare()
        except p.Invalid:
            continue
        if len(src) >= len(old) or src in seen:
            continue
        if trial.scenario and [o['fault'] for o in expected] != [o['fault'] for o in oracle]:
            continue
        seen.add(src)
        yield op, candidate


def replay_steps(original, steps):
    require(isinstance(steps, list) and len(steps) <= BUDGET, 'bad reduction length')
    current = original
    for op in steps:
        current = next((c for name,c in valid_reductions(current) if name == op), None)
        require(current is not None, 'unrecognized reduction step')
    return current
