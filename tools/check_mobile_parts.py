#!/usr/bin/env python3
"""Compare every mobile group proof shard with the canonical generated file.

A segment may invoke a proved replacement evaluator. All theorem
statements, arguments, constants, and joins must otherwise match. Also check
dependency visibility and the exact final reassembly proof.
"""
import argparse
from pathlib import Path
import re
import sys

if not __debug__:
    sys.exit("Run without -O to enable consistency checks.")

NAME=re.compile(r'noncomputable def (mobile(?:Lit|Seg|Join)\d+)P? : Nat := ')
REF=re.compile(r'mobile(?:Lit|Seg|Join)\d+')


def read_blocks(lines):
    for line in lines:
        if line.startswith('noncomputable def mobileTotal :'):
            yield 'mobileTotal',line+''.join(lines)
            return
        m=NAME.match(line)
        if m is None:
            continue
        name=m[1]
        if name.startswith('mobileLit'):
            yield name,line
        else:
            typ=next(lines)
            proof=next(lines)
            assert typ.startswith(f'theorem {name} : Segment ')
            yield name,line+typ+proof


def check(gen,parts):
    with (gen/'MobileGrouped.lean').open() as f:
        pending=dict(read_blocks(f))
    available={}
    owner={}
    active=set()
    leaves=joins=lanes=0

    def visit(module):
        nonlocal leaves,joins,lanes
        assert module not in active, ('cyclic import',module)
        if module in available:
            return available[module]
        if module.startswith('MobileDst') or module in {'Mixed','VectorFinish','SignProof','Deliver'}:
            return {module}
        active.add(module)
        path=parts/(module+'.lean')
        visible={module}
        with path.open() as fp:
            for line in fp:
                if not line.startswith('import '):
                    assert line.startswith('set_option ') or not line.strip()
                    break
                visible.update(visit(line.split()[1]))
            for ref,text in read_blocks(fp):
                assert ref not in owner,('duplicate declaration',ref)
                canonical=pending.pop(ref)
                if ref.startswith('mobileSeg'):
                    if '  Linear.Mixed.checkedSegment ' in text:
                        assert 'Mixed' in visible
                        canonical=canonical.replace('  segment ','  Linear.Mixed.checkedSegment ',1)
                    elif '  Linear.checkedSegment ' in text:
                        assert 'VectorFinish' in visible
                        canonical=canonical.replace('  segment ','  Linear.checkedSegment ',1)
                    elif '  Linear.fastSegment ' in text:
                        assert 'SignProof' in visible
                        canonical=canonical.replace('  segment ','  Linear.fastSegment ',1)
                    leaves+=1
                elif ref.startswith('mobileLit'):
                    lane=int(ref.removeprefix('mobileLit'))
                    assert 'MobileDstChunk'+str(lane//256) in visible, (module,ref)
                    lanes+=1
                elif ref.startswith('mobileJoin'):
                    joins+=1
                else:
                    assert ref=='mobileTotal' and 'MobileDst' in visible
                assert canonical.strip()==text.strip(), (module,ref)
                for k in set(REF.findall(text))-{ref}:
                    assert owner.get(k) in visible,(module,ref,k)
                owner[ref]=module
        active.remove(module)
        available[module]=visible
        return visible

    visit('MobileGrouped')
    assert not pending, f'{len(pending)} declarations never imported'
    assert (lanes,leaves,joins)==(15664,15663,15662)
    print(f"Verified the dependency closure of {len(available):,} grouped modules. "
          f"Matched {lanes:,} literals, {leaves:,} segments, {joins:,} joins and the final proof.")


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--generated',type=Path,default=Path('reflection/generated'))
    cli.add_argument('--parts',type=Path,default=Path('.lake/kernel-audit/parts'))
    opt=cli.parse_args()
    check(opt.generated,opt.parts)
