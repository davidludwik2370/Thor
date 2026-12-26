"""Check every subset of generated collection flags on identical output files."""
from itertools import combinations
import subprocess

from . import standalone

EXAMPLES = ('basic', 'parallel', 'imports', 'no_alloc', 'big_numbers', 'switch_comparisons')


def subsets(path):
    observations = {}

    def probe(argv, **kwargs):
        if argv[0] == 'odin' and not observations:
            entry = argv[2]
            fixed, options = argv[:3], argv[3:]
            if len(options) != 3 or any(not opt.startswith('-collection:') for opt in options):
                raise ValueError('Expected an Odin package and three collection paths')
            cwd = kwargs['cwd']
            original = standalone.observe_all(cwd, entry, True, True)
            for n in range(4):
                for group in combinations(options, n):
                    result = subprocess.run((*fixed, *group), **kwargs)
                    if standalone.observe_all(cwd, entry, True, True) != original:
                        raise RuntimeError('Generated files changed during subset comparison')
                    names = tuple(sorted(arg.partition('=')[0].partition(':')[2] for arg in group))
                    if result.returncode and (result.returncode < 0 or
                                              'Unknown library collection' not in result.stderr):
                        raise RuntimeError(f'Unexpected failure for {names!r}\\n{result.stderr}')
                    observations[names] = result.returncode == 0
        return subprocess.run(argv, **kwargs)

    failures = standalone.exercise(path, probe, collections=True)
    if failures or len(observations) != 8:
        raise RuntimeError(f'Incomplete standalone control for {path.name} {failures!r}')
    return observations


def minimal(results):
    success = [group for group, ok in results.items() if ok]
    return sorted(group for group in success if not any(set(other) < set(group) for other in success))


if __name__ == '__main__':
    for name in EXAMPLES:
        runs = subsets(standalone.THOR.parent / 'examples' / name)
        print(name, minimal(runs))
