"""Offline check of the shipped inputs and records. Full Lean replay is in PROOFS.md."""
from argparse import ArgumentParser
from fractions import Fraction
import gzip
from hashlib import sha256
from itertools import zip_longest
from pathlib import Path
import re
import subprocess
import sys

from test_contract import parse, require

ROOT = Path(__file__).resolve().parent
DATA = ROOT / "Kagome/Certificate/Data"
MASK = (1 << 125) - 1
GRAM = {2: 6, 4: 12, 8: 4, 16: 12, 32: 4}


def packed_words(name):
    """Read the 16-word hexadecimal blocks and their final partial blocks."""
    leaves = sorted(DATA.glob(name.capitalize() + "[0-9][0-9].lean"))
    require(len(leaves) == (1 if name == "triangle" else 60), "leaf count")
    for leaf in leaves:
        text = leaf.read_text(encoding="utf-8")
        body = re.search(r"\.leaf ⟨\[(.*?)\],\s*(0x[\da-f]+), (\d+)⟩", text, re.S)
        require(body is not None, f"missing literal block in {leaf.name}")
        tail = int(body[3])
        require(0 <= tail < 16, f"wrong length in {leaf.name}")
        blocks = [(int(x, 16), 16) for x in body[1].split(",")]
        for value, size in [*blocks, (int(body[2], 16), tail)]:
            for _ in range(size):
                yield value & MASK
                value >>= 125
            require(value == 0, f"overflow in {leaf.name}")


def row_norm(name, expected):
    """Decode every signed coefficient and token, and recompute the squared norm."""
    total = count = 0
    with gzip.open(ROOT / "data" / (name + ".txt.gz"), "rb") as data:
        for count, (word, line) in enumerate(zip_longest(packed_words(name), data), 1):
            if word is None or line is None:
                raise ValueError(f"{name} input length mismatch at row {count}")
            amplitude = (word & ((1 << 20) - 1)) * (-1 if word & (1 << 20) else 1)
            word >>= 21
            decoded = [amplitude]
            charge = rings = 0
            weight = 1
            while word:
                slot = word & 8191
                word >>= 13
                label = slot & 127
                x, y = divmod(slot >> 7, 9)
                if label < 1 or label > 66 or x > 4:
                    raise ValueError(f"bad label or position in {name} row {count}")
                decoded.extend((x, y - 4, label))
                if label >= 64:
                    charge += 1
                else:
                    charge += (0 if label == 1 else label.bit_count()) - 1
                    rings += 1
                    weight *= GRAM.get(label, 1)
            if rings > 5 or charge != 1 or decoded != list(map(int, line.split())):
                raise ValueError(f"{name} packed row or excess mismatch at row {count}")
            total += 6 ** (6 - rings) * weight * amplitude**2
    require(count == expected, f"{name} row count")
    return total


def witness(name, count, limit, threshold, packets):
    d = row_norm(name, count)
    (reported, kinetic, density), shifts = parse(
        (ROOT / "records" / f"contract-{name}.log").read_text(encoding="utf-8")
    )
    require(reported == d and d > 0, f"{name} normalization")
    require(Fraction(kinetic + density, 2*d) == limit < threshold, f"{name} limit")
    print(f"{name}: {count:,} rows, D = {d}, U(1) = {limit} < {threshold}")

    def price(k):
        n = sum(max(0, k-abs(x))*max(0, k-abs(y))*(a+b)
                for (x, y), (a, b) in shifts.items())
        return Fraction(n, 2*d*k*k)

    for k, side, bound in packets:
        require(3*((3*k+22)//3) == side, "compatible side")
        require(price(k) < bound, f"{name} packet {k}")
        print(f"  side {k:,}: {price(k)} < {bound}, fits compatible L >= {side:,}")
    if name == "mobile":
        require(price(28207) >= threshold > price(28208), "mobile crossing")


def staged_files():
    """Check the exact set and bytes of files that Git would commit."""
    def git(*args):
        return subprocess.check_output(["git", *args], cwd=ROOT)
    manifest = (ROOT / "SHA256SUMS").read_bytes()
    entries = {line[66:]: line[:64] for line in manifest.decode().splitlines()}
    entries["SHA256SUMS"] = sha256(manifest).hexdigest()
    index = {}
    for record in git("ls-files", "-s", "-z").split(b"\0"):
        if not record:
            continue
        metadata, filename = record.split(b"\t", 1)
        mode, oid, stage = metadata.split()
        require(mode in (b"100644", b"100755") and stage == b"0", "unexpected Git entry")
        index[filename.decode()] = oid
    require(index.keys() == entries.keys(),
            f"Git file list differs from the manifest: {sorted(index.keys() ^ entries.keys())}")
    # Read the staged blobs, including any effects of Git filters or line endings.
    blobs = subprocess.run(["git", "cat-file", "--batch"], cwd=ROOT,
                           input=b"".join(x + b"\n" for x in index.values()),
                           stdout=subprocess.PIPE, check=True).stdout
    pos = 0
    for filename, oid in index.items():
        end = blobs.index(b"\n", pos)
        key, kind, size = blobs[pos:end].split()
        pos = end + 1
        require(key == oid and kind == b"blob", "unexpected Git object")
        require(sha256(blobs[pos:pos+int(size)]).hexdigest() == entries[filename],
                f"staged content changed: {filename}")
        pos += int(size) + 1
    require(pos == len(blobs), "trailing Git data")
    print(f"Git index matches all {len(entries)} release files.")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--staged", action="store_true",
                        help="also compare the Git index with the release manifest")
    args = parser.parse_args()
    for tool in ("check_files.py", "check_triangle_batches.py", "audit.py"):
        subprocess.run([sys.executable, "-B", "tools/" + tool], cwd=ROOT, check=True)
    if args.staged:
        staged_files()
    witness("triangle", 10026, Fraction(444281162, 2700549781), Fraction(1, 6),
            [(388, 1185, Fraction(1, 6))])
    witness("mobile", 600000, Fraction(36264323207558, 284487583090485), Fraction(51, 400),
            [(35, 126, Fraction(3, 20)), (28208, 84645, Fraction(51, 400))])
    print("Offline checks passed. See PROOFS.md for the full Lean build.")


if __name__ == "__main__":
    main()
