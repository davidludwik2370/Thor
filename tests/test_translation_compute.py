"""Kernel replay from both complete token streams, independent of the helper/cache."""
from pathlib import Path
import shutil
import unittest

from tests import test_rust_compiler as base
from tools import verify_translation as verify
from tools.translation_flow import canon, words

FIX = Path(__file__).parent / 'fixtures/composition'
TYPED = '''import ThorPayload
open ThorCompute
def plan : Plan := ⟨64,1,[
  (.scalar ⟨.w8,false⟩ (.add (.square .arg) 1),⟨false,20⟩),
  (.scalar ⟨.w32,true⟩ (.cast ⟨.w8,true⟩ .arg),⟨false,128⟩),
  (.count false,⟨false,8⟩),
  (.color,⟨false,3⟩),
  (.count true,⟨false,5⟩),
  (.array 2 1,⟨false,4⟩),
  (.pair,⟨false,1⟩),
  (.scale true,⟨true,0⟩),
  (.scalar ⟨.w8,false⟩ (.cast ⟨.w16,true⟩ (.sub .arg 1)),⟨false,0⟩),
  (.scale false,⟨false,15⟩)]⟩
'''


def ledgers(source, output):
    return ([w.text for w in canon(source)], [w.text for w in canon(output, target=True)])


def wide_inputs():
    # Change inputs only. There are no expected results in this plan.
    source = (FIX / 'typedrun/main.thor').read_text()
    plan = TYPED
    for a, b, x, y in (
        ('case 1:', 'case 2:', '⟨64,1,[', '⟨64,2,['),
        ('(x: u8) -> u8', '(x: u128) -> u128', '.w8,false⟩ (.add', '.w128,false⟩ (.add'),
        ('f0(20)', 'f0(18446744073709551617)', 'false,20⟩', 'false,18446744073709551617⟩'),
        ('f2(8)', 'f2(0)', 'false,8⟩', 'false,0⟩'),
        ('f3(3)', 'f3(0)', 'false,3⟩', 'false,0⟩'),
        ('f4(5)', 'f4(0)', 'false,5⟩', 'false,0⟩'),
        ('f6(1)', 'f6(65538)', 'false,1⟩', 'false,65538⟩'),
        ('f7(-0.0)', 'f7(-3.0)', 'true,0⟩', 'true,3⟩'),
    ):
        source = source.replace(a, b)
        plan = plan.replace(x, y)
    return source, plan


def typed_script(src, dst, plan=TYPED):
    text = plan + f'''def src := {words(src)}
def dst := {words(dst)}
example := accepted 64 plan src dst (by decide +kernel)
example : ¬ accepts 32 plan src dst := by decide +kernel
'''
    if plan != TYPED:
        return text
    for before, after in [
        ('145','401'), ('128','127'), ('28','36'), ('120','24'), ('255','65535'),
        ('0h8000000000000000','0h0000000000000000'), ('0h40f00000','0h40f00001'),
        ('type_elem_type','type_of'), ('type_proc_return_type','procedure_of'),
        ('i8','u8'), ('..<','..='), ('Blue','Red'), ('color','n'),
    ]:
        at = len(dst)-1-dst[::-1].index(before)
        # Prove that replacing just one token in the actual generated
        # program is rejected. The source-led plan stays fixed.
        text += f'example : ¬ accepts 64 plan src (dst.set {at} "{after}") := by decide +kernel\n'
    return text


class Compute(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke

    def emitted(self, raw):
        self.source.write_text(raw)
        proc = self.invoke('rust', command='transpile', directory=True)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        return ledgers(raw, (Path(proc.stdout.strip()) / 'main.odin').read_text())

    def test_native(self):
        typed = '145 -128 28 Blue 120 [4, 8, 5] Pair{n = 1, color = "Green"} -0 255 7.5'
        wide = '36893488147419103234 -128 0 Red 1 [4, 8, 5] Pair{n = 2, color = "Blue"} -1.5 255 7.5'
        for name in ('typedrun', 'wide', 'bigstatic', 'deep_policy'):
            self.source.write_text(wide_inputs()[0] if name == 'wide' else (FIX/name/'main.thor').read_text())
            for flags in ([], ['-disable-assert'], base.UNCHECKED):
                with self.subTest(name=name, flags=flags):
                    proc = self.invoke('rust',flags=flags)
                    self.assertEqual(proc.returncode, 0, proc.stderr)
                    if name == 'typedrun':
                        self.assertEqual(proc.stdout.strip(), typed)
                    elif name == 'wide':
                        self.assertEqual(proc.stdout.strip(), wide)
                    elif name == 'deep_policy':
                        self.assertEqual(proc.stdout.strip(), '1296 16 36 25')
                    else:
                        self.assertIn('497579437110203813, 26770423771', proc.stdout)
                        self.assertIn('digit = [7, 0, 0, 0]', proc.stdout)
                        self.assertIn('digit = [12, 0, 0, 0]', proc.stdout)

    @unittest.skipUnless(shutil.which('lean'), 'Lean required')
    def test_certificates(self):
        from tools.translation_pair import replay as check_names
        from tools.translation_project import collect

        with verify.kernel((*verify.PROJECT_MODELS, 'ThorCompute','ThorPayload','ThorDigits')) as (lean, script):
            script.write_text(typed_script(*self.emitted((FIX/'typedrun/main.thor').read_text())))
            lean(str(script))
            raw, plan = wide_inputs()
            script.write_text(typed_script(*self.emitted(raw), plan=plan))
            lean(str(script))
            lean(str(FIX / 'compute.lean'))
            script.write_text(big_script(*self.emitted((FIX/'bigstatic/main.thor').read_text())))
            lean(str(script))
            # Rebuild an altered source with a larger value than a single
            # 4-limb backing block can hold, keeping the same rational inputs.
            raw = (FIX/'bigstatic'/'main.thor').read_text().replace('123456789012345678901234567890', str(2**272+1))
            script.write_text(big_script(*self.emitted(raw)))
            lean(str(script))
            for mode in ('required', 'normal', 'aggressive', 'override'):
                for name in ('policy', 'deep_policy'):
                    with self.subTest(mode=mode, name=name):
                        project = collect(base.RUST, FIX/name, verify.Unit, mode=mode, cache=self.root/'cache')
                        project.replay(lean, script)
                        result = check_names(base.RUST, project, lean, script)
                        self.assertEqual(result['status'], 'checked', result)


def big_script(src, dst):
    # Propose links and base-2^63 blocks, including the padding. Every
    # reference and every digit must be reconstructed from this proposal.
    from tools.translation_flow import quote
    refs, blocks = [], []
    for i, tok in enumerate(dst):
        if not tok.startswith('__big_data_'):
            continue
        if dst[i+1] == ':=':
            start = dst.index('{', i)
            end = dst.index(';', start)
            digits = ','.join(str(int(x)) for x in dst[start+1:end:2])
            blocks.append(f'⟨{quote(tok)},[{digits}]⟩')
        elif len(refs) < 6:
            if dst[i+5] not in ('true', 'false'):
                raise ValueError('missing sign')
            refs.append(f'⟨{quote(tok)},{dst[i+5]}⟩')
    a,b,c,d,e,f = refs
    return f'''import ThorDigits
open ThorDigits
def input : Input := ⟨{int(src[10])},2,1,⟨1,3⟩,25⟩
def output : Output := ⟨{a},{b},⟨{c},{d}⟩,⟨{e},{f}⟩,[{','.join(blocks)}]⟩
def src := {words(src)}
def dst := {words(dst)}
example := accepted src dst input output (by decide +kernel)
def agrees (x : Input) (o : Output) := accepts x.tokens o.tokens x o
-- Both ledgers change consistently. A stale value, invalid limb, wrong
-- sign or duplicate definition still fails on its mathematical evidence.
example : ¬ agrees {{input with addend := 2}} output := by decide +kernel
example : ¬ agrees {{input with decimal := 24}} output := by decide +kernel
example : ¬ agrees input {{output with table := output.table ++ output.table}} := by decide +kernel
example : ¬ agrees input {{output with table := output.table.drop 1}} := by decide +kernel
example : ¬ agrees input {{output with b := output.a}} := by decide +kernel
example : ¬ agrees input {{output with c := output.d}} := by decide +kernel
example : ¬ agrees input {{output with a := {{output.a with neg := !output.a.neg}}}} := by decide +kernel
example : ¬ agrees input {{output with table := output.table.map fun b =>
    {{b with digits := b.digits.set 1 radix}}}} := by decide +kernel
example : ¬ canonical 14 24 ⟨7,12⟩ := by decide +kernel
example : ¬ canonical 7 12 ⟨1,0⟩ := by decide +kernel
example : canonical (-7) 12 ⟨-14,24⟩ := by decide +kernel
'''
