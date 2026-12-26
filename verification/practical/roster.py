"""Use the reviewed release roster plus every rule citation and selected interaction tests."""
import re
from tools import translation_gate as gate

# Import the complete bounded test modules, even when an individual oracle
# is not cited in the semantics register yet. Discover through the native runner.
EXTRA = ('fn_safety_generated', 'fn_safety_branches', 'fn_owner_transfers',
         'deferred_exits', 'fn_named_owners', 'evaluation_order', 'evaluation_hardening',
         'vet_compositions', 'rust_disk_cache', 'worker_composition', 'project_contract_composition')


def selection(floor):
    tests = set(floor['tests']).union(*(r['tests'] for r in floor['rules'].values()))
    extra = r'^tests\.test_(?:' + '|'.join(EXTRA) + r')\.'
    pattern = gate.RELEASE_MODULES + '|' + extra
    rest = sorted(name for name in tests if not re.search(pattern, name))
    return pattern + '|^(?:' + '|'.join(map(re.escape, rest)) + ')$'


if __name__ == '__main__':
    print(selection(gate.load(gate.FLOOR)))
