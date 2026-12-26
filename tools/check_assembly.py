"""Write conditional Lean tests for the exact generated row/column joins.

The tests preserve the column, row, and transitivity expressions unchanged.
They quantify the numerical checks explicitly as hypotheses. Checking this
file exercises proof assembly, leaving the numerical proofs to their modules.
"""
import argparse
from pathlib import Path
import re
from textwrap import indent


def network(root,key):
    if key:
        path=root/'MobileKeyLayers.lean'
        definitions=(root/'MobileKeyData.lean').read_text()
        row='MobileKeyRow'
        col='MobileKeyCol'
        label='key'
        inputs=['mobileKeyRouteSrc','mobileKeyRouteA','mobileKeyRouteB','mobileKeyRouteDst']
        width=64
    else:
        path=root/'MobileNetwork.lean'
        definitions=(root/'MobileMid.lean').read_text()
        row='MobileGridRow'
        col='MobileGridCol'
        label='event'
        inputs=['mobileEventsSrc','mobileEventsMiddleA','mobileEventsMiddleB','mobileEventsDst']
        width=256
    text=path.read_text()
    test=text.split('\ntheorem ',1)[1].split('#print',1)[0].split('end Kagome',1)[0].strip()
    setup=[]
    binders=[]
    locals=[]
    if not key:
        locals+=inputs[::3]
    for name,expr in re.findall(r'noncomputable def (\w+) : List Nat := (.+)',definitions):
        assert name in inputs
        refs=re.findall(r'\w+',expr)
        assert len(refs)==64
        locals.extend(refs)
        setup.append(f'let {name} := {expr}')
    ordered=inputs[:2]+[inputs[3],inputs[2]]
    for q in ordered:
        binders.append((q+'Ok',f'{q}.length ≤ {width}*64'))
    for side in range(2):
        for j in range(64):
            part=(root/f'{col}{side}_{j}.lean').read_text()
            q,t=re.search(r'theorem (\w+) : (ColumnPerm .+) :=',part).groups()
            binders.append((q,t))
    for i in range(64):
        part=(root/f'{row}{i}.lean').read_text()
        q,t=re.search(r'theorem (\w+) : (RowPerm .+) :=',part).groups()
        binders.append((q,t))
    for name in ordered:
        test=test.replace('(by decide +kernel)',name+'Ok',1)
    assert 'decide' not in test
    body='have '+test.replace('\ntheorem ','\nhave ')
    final,goal=re.search(r'have (\w+Perm|mobileKeyRoute) :\s*([^:=]+) :=',body).groups()
    lines=['theorem '+label+'Assembly ('+' '.join(locals)+' : List Nat) :']
    lines.extend('    '+x for x in setup)
    lines.extend(f'    {t} →' for _,t in binders)
    lines.append(f'    {goal} := by')
    lines.append('  intro '+' '.join([x.split()[1] for x in setup]+[q for q,_ in binders]))
    lines.append(indent(body,'  '))
    lines.append('  exact '+final)
    lines.append('#print axioms '+label+'Assembly')
    return '\n'.join(lines)+'\n'


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--generated',type=Path,default=Path('generated'))
    cli.add_argument('--keys',type=Path,default=Path('keys'))
    cli.add_argument('--output',type=Path,default=Path('Assembly.lean'))
    args=cli.parse_args()
    assert args.output.suffix=='.lean'
    text='''import Grid

/-! The local numerical obligations appear as explicit hypotheses. -/
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 16384
set_option Elab.async false
namespace Kagome.Certificate.Fast.MobilePreflight

'''
    for root,key in [(args.generated,False),(args.keys,True)]:
        text+=network(root,key)+'\n'
    args.output.write_text(text+'end Kagome.Certificate.Fast.MobilePreflight\n')


if __name__=='__main__':
    main()
