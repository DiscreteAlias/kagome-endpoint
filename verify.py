"""Offline check of the shipped inputs and records. Full Lean replay is in PROOFS.md."""
from argparse import ArgumentParser
import csv
from fractions import Fraction
import gzip
from hashlib import sha256
from itertools import zip_longest
import json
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


def kernel_records():
    """Rebuild the Actions plan and match the module logs to its receipts."""
    folder = ROOT / "records/kernel"
    meta = json.loads((folder / "run.json").read_bytes())
    plan = {k: meta[k] for k in ("revision", "run", "toolchain")}
    modules = plan["modules"] = {}
    logs, objects = {}, set()
    pinned = {line[66:]: line[:64] for line in (ROOT / "SHA256SUMS").read_text().splitlines()}
    for table in ("common", "rows-00-09", "rows-10-19", "pairs"):
        with (folder / (table + ".csv")).open(newline="") as f:
            for row in csv.DictReader(f):
                name, src, digest = row["module"], row["source"], row["source_sha256"]
                require(name not in modules, "duplicate receipt for " + name)
                modules[name] = dict(src=src, hash=digest, deps=row["imports"].split(), owner=row["owner"])
                if not src.startswith(".lake/parallel/generated/"):
                    require(pinned.get(src) == digest, "source mismatch for " + name)
                obj = row["olean_sha256"]
                require(re.fullmatch(r"[0-9a-f]{64}", obj) and obj not in objects, "object digest for " + name)
                objects.add(obj)
                logs[name] = int(row["log_bytes"]), row["log_sha256"]
    packed = json.dumps(plan, sort_keys=True, indent=1).encode()
    require(len(modules) == 3477 and sha256(packed).hexdigest() == meta["plan_sha256"], "kernel plan")

    def imports(root):
        seen, todo = set(), [root]
        while todo:
            name = todo.pop()
            if name not in seen:
                seen.add(name)
                todo.extend(modules[name]["deps"])
        return seen

    mobile = imports("evaluations.PairsMobile")
    triangle = imports("evaluations.PairsTriangle")
    require(mobile | triangle <= imports("evaluations.Results"), "missing certificate")
    require(all(f"MobileSrc{i:02}Part{j}" in mobile for i in range(60) for j in range(20)),
            "mobile source coverage")
    require(all(f"MobileGroupedPart{i}" in mobile for i in range(979)), "mobile contractions")
    require(all(f"TriangleSrc00Part{i}" in triangle for i in range(40)) and
            all(f"TriangleGroupedPart{i}" in triangle for i in range(53)), "triangle coverage")

    # The join inserts one newline after every log, including empty logs.
    stream = (folder / "columns.log").read_bytes()
    pos = 0
    for name, (size, expected) in sorted(logs.items()):
        end = pos + size
        require(size >= 0 and sha256(stream[pos:end]).hexdigest() == expected
                and stream[end:end+1] == b"\n", "log mismatch for " + name)
        pos = end + 1
    final = (folder / "FinalCheck.log").read_bytes()
    require(stream[pos:] == final + b"\nBoth complete witness certificates and packet identities passed kernel replay.\n",
            "final Lean import")
    print(f"Matched {len(modules):,} module receipts and the final Lean import to run {meta['run']}.")


def physics_records():
    """Check the upstream inventory and compare printed dependencies with v0.1.0."""
    folder = ROOT / "records/kernel"
    expected = {p[66:-5].replace("/", ".") for p in (ROOT / "records/upstream-sources.sha256").read_text().splitlines()
                if p.endswith(".lean")}
    built = re.findall(r"^Checking upstream \d+/156 (\S+)$", (folder / "upstream.log").read_text(), re.M)
    require(set(built) == expected and len(built) == len(expected) == 156, "upstream modules")

    def dependencies(path):
        found = re.findall(r"^'([^'\n]+)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)",
                           path.read_text(), re.M)
        result = {name: set(axioms.replace(",", " ").split()) for name, axioms in found}
        require(len(result) == len(found) == 118, "physics audit coverage")
        return result

    old = dependencies(ROOT / "records/v3/full-physics.log")
    new = dependencies(folder / "full-physics.log")
    compiler = {"Lean.trustCompiler", "Lean.ofReduceBool"}
    require(new.keys() == old.keys(), "changed physics declaration set")
    removed = [name for name in old if new[name] != old[name]]
    require(len(removed) == 20 and all(old[n] - new[n] == compiler and new[n] <= old[n] for n in removed),
            "unexpected change to physics dependencies")
    print("Verified 156 upstream module names and 118 physics reports. Both compiler dependencies dropped from 20.")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--staged", action="store_true",
                        help="also compare the Git index with the release manifest")
    args = parser.parse_args()
    for tool in ("check_files.py", "check_triangle_batches.py"):
        subprocess.run([sys.executable, "-B", "tools/" + tool], cwd=ROOT, check=True)
    kernel_records()
    physics_records()
    reports = [ROOT / "records/kernel" / f for f in ("replay.log", "columns.log", "full-physics.log")]
    subprocess.run([sys.executable, "-B", "tools/audit.py", *reports], cwd=ROOT, check=True)
    if args.staged:
        staged_files()
    witness("triangle", 10026, Fraction(444281162, 2700549781), Fraction(1, 6),
            [(388, 1185, Fraction(1, 6))])
    witness("mobile", 600000, Fraction(36264323207558, 284487583090485), Fraction(51, 400),
            [(35, 126, Fraction(3, 20)), (28208, 84645, Fraction(51, 400))])
    print("Offline checks passed. See PROOFS.md for the full Lean build.")


if __name__ == "__main__":
    main()
