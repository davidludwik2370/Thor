"""Check all original bridge types against the interim readers and five passes.

Residual variables are explicit and mandatory. The generated conditional
theorems are in a separate namespace. Do not use this as a release importer.
"""
import re
from verification.part_c import check as base


def projections():
    result = {}
    for pass_name, labels in {
        'load': 'start replies files toolchain assemble',
        'inspect': 'start header scanner literal expression statement packet register lookup specialize mandatory',
        'lower': 'start dispatch operand place control call ownership host nested',
        'emit': 'start print helper library storage worker finish',
        'send': 'start files command retry',
    }.items():
        for label in labels.split():
            key = 'ground' + pass_name.capitalize() + label.capitalize()
            result[key] = f'(d.branches h.native).{pass_name}.{label}'
    for name, projection in [('TargetLanguage','final'), ('CacheOrdinary','hot'), ('CacheIsolated','cold')]:
        result['ground'+name] = '(d.branches h.native).'+projection
    for name, projection in [
        ('LanguageThor','source'), ('LanguageOdin','target'), ('DomainAll','scope'),
        ('ImplementationRun','shipped'), ('RejectionReport','errors'),
        ('ScopeInhabited','witness'), ('ScopeRejection','rejection'),
    ]:
        result['ground'+name] = '(d.ground h.native).'+projection
    result['nativeRegister'] = 'Extent.entries h Register.allLinked'
    return result


def module(tail, tasks):
    start = '--! C5.4 bridge\n'
    base.need(tail.count('sorry -- binding')==4 and start in tail,'invalid binding partition')
    text = tail[tail.index(start):].removesuffix(base.FOOT).replace('-- INSERT REVIEWED REGISTER','')
    claims = projections()
    expected = {n for n,t in tasks.items() if t['kind']=='bridge'}
    base.need(set(claims)==expected and len(expected)==47,'unexpected correspondence claims')
    base.need(text.count('sorry -- bridge')==47,'unexpected claim bodies')
    prelude = '''import P3Extent

namespace Production.Conditional
open PartC
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
variable (d : Development) (h : Extent.Conditions d)
include h


'''
    blocks = [prelude]
    seen = set()
    for chunk in text.split('--! ')[1:]:
        category, body = chunk.split('\n',1)
        name = body.split()[1]
        base.need(name not in seen and name in tasks,'unknown or duplicate claim '+name)
        step, kind, *uses = category.split()
        base.need((step,kind,uses)==(tasks[name]['step'], tasks[name]['kind'], tasks[name]['needs']),
                  'changed case assignment '+name)
        if name in claims:
            base.need(kind=='bridge' and body.count('sorry -- bridge')==1,'unexpected proof '+name)
            body = body.replace('sorry -- bridge','exact '+claims[name])
        else:
            base.need(kind=='join', 'unexpected join '+name)
            for old in uses:
                if old in seen:
                    body = re.sub(r'\b'+old+r'\b', '('+old+' d h)',body)
        blocks.append('-- '+category+'\n'+body)
        seen.add(name)
    base.need(seen == expected | {'production','nativeGround','nativeCases','releaseRoot'},
              'incomplete composition')
    blocks.append('''
theorem commandRoot :
    CheckedDelivery d.contract.raw published ∧ ∀ t ∈ registered, justifiesTicket t := by
  obtain ⟨whole,entry⟩ := releaseRoot d h
  exact ⟨includeDeferred rfl whole h.refusal,entry⟩

end Production.Conditional
''')
    code = ''.join(blocks)
    for old, new in {'published':'d.boundary','implementation':'d.compiler',
                     'inductionPlan':'d.inductionPlan','justifiesTicket':'(Extent.justifies d)',
                     'registered':'Register.registered'}.items():
        code = re.sub(r'\b'+old+r'\b',new,code)
    base.need('sorry' not in code,'residual admission in composition')
    return code
