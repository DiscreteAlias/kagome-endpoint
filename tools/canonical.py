"""Generate packed routing witnesses and row checks from the Lean project root.

Lean checks every generated assertion against the original packed data.
The generator leaves the trial rows and numerical conclusions unchanged.
"""
import argparse
import gzip
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
W, N = 125, 256
LENGTH = {"triangle": 10026, "mobile": 600000}


def read_keys(root, tag):
    with gzip.open(root / "data" / (tag + ".txt.gz"), "rb") as data:
        for line in data:
            _, *v = map(int, line.split())
            if not (0 < len(v) <= 24 and len(v) % 3 == 0):
                raise ValueError("malformed row")
            slots = zip(v[::3], v[1::3], v[2::3])
            key = sum((128 * (9*x+y+4) + t) << (13*i)
                      for i, (x, y, t) in enumerate(slots))
            if not 0 < key < 1 << 104:
                raise ValueError("key outside packed range")
            yield key


def routing_inputs(root, tag):
    keys = list(read_keys(root, tag))
    count = len(keys)
    if count != LENGTH[tag] or len(set(keys)) != count:
        raise ValueError("wrong count or duplicate word")
    source = []
    step = count if tag == "triangle" else 10000
    for i in range(0, count, step):
        part = keys[i:i+step]
        # Each Packed.Batch retains its last block, including when leftover = 0.
        source.extend(part)
        source.extend([0] * (16-len(part) % 16))
    size = 1 << (len(source)-1).bit_length()
    padding = (size-len(source)) // 16
    source.extend([0] * (16*padding))
    destination = sorted(keys) + [0] * (size-count)
    return source, destination, padding


def shape_modules(out, tag):
    if tag == "triangle":
        return
    names = []
    for i in range(60):
        name = f'mobile{i:02}'
        names.append(name)
        (out / f'CanonicalMobile{i:02}.lean').write_text(f'''import Kagome.Certificate.CanonicalQuick
import Kagome.Certificate.Data.Mobile{i:02}

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem {name}_shaped : {name}.shaped = true := quick_sound (by decide +kernel)

end Kagome.Certificate.Packed
''')
    text = 'import Kagome.Certificate.Data.Mobile\n'
    text += ''.join(f'import Kagome.Certificate.Canonical{name.capitalize()}\n' for name in names)
    text += '\nset_option autoImplicit false\nnamespace Kagome.Certificate.Packed\n\n'
    node = 0
    while len(names) > 1:
        level = []
        for i in range(0, len(names)-1, 2):
            a, b = names[i:i+2]
            node += 1
            name = f'mobileNode{node}'
            text += (f'theorem {name}_shaped : {name}.shaped = true := '
                     f'shape_join {a}_shaped {b}_shaped\n')
            level.append(name)
        names = level + (names[-1:] if len(names)%2 else [])
    text += f'''
theorem mobile_shaped : mobile.shaped = true := {names[0]}_shaped

theorem mobile_padding : ∀ w ∈ mobile.rows,
    ∀ i j, i ≤ j → j < 8 → label w i = 0 → label w j = 0 ∧ location w j = 0 :=
  fun w hw => shape_padding ((treeShape mobile).mp mobile_shaped w hw)

end Kagome.Certificate.Packed
'''
    (out / 'CanonicalMobileData.lean').write_text(text)
    (out / 'CanonicalMobile.lean').write_text('''import Kagome.Certificate.CanonicalBase
import Kagome.Certificate.CanonicalMobileData
import Kagome.Certificate.Checks.Mobile

namespace Kagome.Certificate.Packed

theorem mobile_canonical :
    ∀ u ∈ Replay.decoded mobile, Replay.Canonical Local.sparseTables.weights u :=
  mobile_checked.canonical mobile_legal mobile_shaped

end Kagome.Certificate.Packed
''')


def route_module(root, out, tag):
    from route import certificate
    source, destination, padding = routing_inputs(root, tag)
    name = tag + 'KeyRoute'
    cap = tag.capitalize()
    count = LENGTH[tag]
    print(f'{tag}: {count} keys, {len(source)} lanes, {padding} extra zero blocks', flush=True)
    proof = certificate(source, destination, w=W, n=N, name=name)
    heartbeat = 500000000 if tag == 'triangle' else 0
    header = f'''import Kagome.Certificate.CanonicalAsc
import Network

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats {heartbeat}
set_option Elab.async false

namespace Kagome.Certificate.Packed
open Fast

'''
    tail = f'''
theorem {tag}_ascending : ascending {W} {N} {count} {name}Dst = true := by decide +kernel

end Kagome.Certificate.Packed
'''
    if tag == 'mobile':
        proof = proof.replace('def mobileKeyRoute','noncomputable def mobileKeyRoute')
    (out / f'Canonical{cap}Route.lean').write_text(header+proof+tail)
    heartbeat = 50000000 if tag == 'triangle' else 0
    depth = 50000 if tag == 'triangle' else 200000
    (out / f'Canonical{cap}Unique.lean').write_text(f'''import Kagome.Certificate.Canonical{cap}
import Kagome.Certificate.Canonical{cap}Route
import Kagome.Certificate.CanonicalSource

set_option autoImplicit false
set_option maxHeartbeats {heartbeat}
set_option maxRecDepth {depth}
set_option Elab.async false

namespace Kagome.Certificate.Packed

theorem {tag}_source : source {tag} {padding} = {name}Src := by decide +kernel

theorem {tag}_unique :
    (Replay.decoded {tag}).Pairwise (fun u v => u.tokens ≠ v.tokens) :=
  unique_of_route (by decide +kernel) {tag}_shaped {tag}_source
    {name} {tag}_ascending

#print axioms {tag}_canonical
#print axioms {tag}_unique

end Kagome.Certificate.Packed
''')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('tag', choices=('triangle', 'mobile', 'both'))
    parser.add_argument('--root', type=Path, default=Path.cwd(), help='Lean project root')
    parser.add_argument('--out', type=Path, help='Destination of generated .lean modules')
    parser.add_argument('--network', type=Path, default=HERE / 'network', help='Directory containing route.py')
    parser.add_argument('--shapes-only', action='store_true')
    args = parser.parse_args()
    sys.path.insert(0, str(args.network.resolve()))
    out = args.out or args.root / 'Kagome' / 'Certificate'
    out.mkdir(parents=True, exist_ok=True)
    for tag in ('triangle','mobile') if args.tag == 'both' else [args.tag]:
        shape_modules(out, tag)
        if not args.shapes_only:
            route_module(args.root, out, tag)


if __name__ == '__main__':
    main()
