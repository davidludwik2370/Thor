"""The work ledger tracks dependencies without granting proof credit."""
import unittest

from tools import translation_assumptions as claims, translation_gate as gate
from tools import translation_steps as steps


class Work(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = gate.inventory()
        cls.index = cls.report['composition_work']

    def test_partition_including_non_b_routes(self):
        work = self.index
        owners = [f for step in work['steps'].values() for f in step['owns']]
        self.assertCountEqual(owners, claims.DUTIES['8.13b'].split())
        expected = {r+'/'+k:row['correspondence']['inputs'][k] for r,row in self.report['rules'].items()
                    for k,o in row['obligations'].items() if not o['model']}
        self.assertEqual({r:d['inputs'] for r,d in work['routes'].items()},expected)
        for route,data in work['routes'].items():
            related = {name for name,s in work['steps'].items() if route in s['routes']}
            self.assertEqual(set(data['steps']), related)
            owned = {x for name in related for x in work['steps'][name]['owns']}
            self.assertEqual(data['other'], [x for x in expected[route] if x not in owned])

    def test_preserve_production_and_field_inputs(self):
        links = self.report['correspondence']
        self.assertEqual(self.index['requirements'].keys(),links['facts'].keys())
        for goal,row in self.index['requirements'].items():
            self.assertEqual(row['sites'],links['facts'][goal]['sites'])
            self.assertEqual(row['requires'],links['facts'][goal]['requires'])
            expected = [s+'.'+f for s,fields in links['fields'].items()
                        for f,keys in fields['links'].items() if goal in keys]
            self.assertCountEqual(row['fields'],expected)
        for row in self.index['steps'].values():
            self.assertNotIn('complete',row)
            self.assertNotIn('proved',row)

    def test_lost_conclusions_and_misassigned_requirements(self):
        first = steps.STEPS[0]
        mistakes = [steps.STEPS[:-1],steps.STEPS[1:]+steps.STEPS[1:2]]
        for i,val in [(1,'intent.availability'),(1,'dispatch.all dispatch.all'),(2,'missing'),
                      (3,'ThorBoundary.unknown'),(4,''),(5,' ')]:
            mistakes.append(((*first[:i],val,*first[i+1:]),*steps.STEPS[1:]))
        for plan in mistakes:
            with self.subTest(first=plan[0][1]),self.assertRaises(ValueError):
                steps.ledger(self.report,plan)

    def test_readable_edition(self):
        doc = steps.DOC.read_text(encoding='utf8')
        self.assertEqual(steps.render(self.index,doc),doc)
        with self.assertRaisesRegex(ValueError,'marker'):
            steps.render(self.index,doc+steps.MARKER)
