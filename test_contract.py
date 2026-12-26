"""Regression tests for the native Lean contraction. --certificates adds
a fresh replay of both compressed inputs in increasing size.
"""
import argparse
from fractions import Fraction
import gzip
from hashlib import sha256
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parent
EXE = ROOT / ".lake/build/bin/contract"
S = 6**5


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def invoke(data, mode="raw", rejection=None):
    proc = subprocess.run([EXE, mode], input=data, capture_output=True)
    if rejection is not None:
        require(proc.returncode == 2 and rejection.encode() in proc.stderr,
                (data[:120], rejection, proc.returncode, proc.stderr))
        print("Rejected", rejection)
        return
    require(proc.returncode == 0, proc.stderr)
    require(proc.stdout.endswith(f"PASS {mode}\n".encode()), "missing success line")
    return proc.stdout.decode("ascii")


def parse(text):
    shifts = {}
    packets = {}
    for line in text.splitlines():
        fields = line.split()
        if line.startswith("D H0 P "):
            d, h, p = map(int, fields[3:])
        elif line.startswith("shift "):
            x, y, *v = map(int, fields[1:])
            require(len(v) == 5 and (x, y) not in shifts, line)
            shifts[x, y] = sum(v[:3]), sum(v[3:])
        elif line.startswith("Packet linear constant min_n "):
            linear, constant, min_n = map(int, fields[4:])
        elif line.startswith("Packet "):
            packets[int(fields[1])] = Fraction(fields[2])
        elif line.startswith("U(1) "):
            limit = Fraction(fields[1])
    require(list(map(sum, zip(*shifts.values()))) == [h, p], "column sums")
    require(limit == Fraction(h+p, 2*d), "limit quotient")
    require(min_n == max(max(abs(x), abs(y)) for x, y in shifts), "packet radius")
    require(set(packets) == {35, 100000}, "missing packet")
    for n, value in packets.items():
        num = sum(max(0, n-abs(x))*max(0, n-abs(y))*sum(v) for (x, y), v in shifts.items())
        require(value == Fraction(num, 2*d*n*n), "finite square multiplicity")
        require(num == (h+p)*n*n + linear*n + constant, "packet polynomial")
    return (d, h, p), shifts


def controls():
    fixtures = [
        ("isolated bridge", b"1 0 0 64", (6*S, 12*S, 8*S)),
        ("adjacent pair on ring", b"1 0 0 3", (S, 4*S, 2*S)),
        ("vacant ring and two bridges", b"1 0 0 1 0 0 64 0 0 65", (S, 4*S, 8*S//6)),
        ("constructive hop", b"1 0 0 64\n1 0 0 5", (7*S, 18*S, 8*S)),
        ("opposite sign", b"1 0 0 64\n-1 0 0 5", (7*S, 14*S, 8*S)),
        ("destructive hops including one shift", b"1 0 0 64\n1 0 0 10", (7*S, 12*S, 8*S)),
    ]
    for name, source, expected in fixtures:
        triple, shifts = parse(invoke(source+b"\n"))
        require(triple == expected, (name, expected, triple))
        print("Verified", name, *triple)
    require(shifts == {(-1, 0): (-S, 0), (0, 0): (14*S, 8*S), (1, 0): (-S, 0)},
            "missing translated adjoint")
    require(parse(invoke(b"-1 0 0 10\n-1 0 0 64")) == (triple, shifts),
            "row permutation or overall sign changed the answer")
    scaled = parse(invoke(b"-1000000 0 0 10\n-1000000 0 0 64"))[0]
    require(scaled == tuple(x * 10**12 for x in triple), "amplitude scaling")
    print("Verified both translated adjoints, row order, global sign and amplitude scaling")
    for source, rejection in [
        (b"", "expected 1 to 600000 rows"),
        (b"1 0 0 64\n-1 0 0 64", "duplicate translation class"),
        (b"1 0 0 1 0 0 64 0 0 64", "repeated or unsorted factor"),
        (b"1 0 0 3 0 0 4", "repeated ring"),
        (b"1 0 0 1 0 2 64 0 1 64", "unsorted positions"),
        (b"1 0 0 67", "coordinate or label out of range"),
        (b"1 0 0 0", "coordinate or label out of range"),
        (b"1 0 0 2 5 0 64", "coordinate or label out of range"),
        (b"1 0 0 2 1 -5 64", "coordinate or label out of range"),
        (b"1 0 0 4", "excess must be one"),
        (b"1 0 1 64", "first position must be the origin"),
        (b"1 0 0 64 0", "expected an amplitude and triples"),
        (b"1 0 0 64\n\n", "expected an amplitude and triples"),
        (b"0 0 0 64", "invalid amplitude"),
        (b"1000001 0 0 64", "invalid amplitude"),
        (b"1 0 0 abc", "expected a decimal integer"),
        (b"1 0 0 3 0 1 2 0 2 2 0 3 2 0 4 2 1 0 2", "more than five rings"),
        (b"1" + b" 0 0 64"*9, "more than eight factors"),
    ]:
        invoke(source, rejection=rejection)
    invoke(b"1 0 0 3", "triangle", "expected 10026 translation classes")
    invoke(b"1 0 0 3", "mobile", "expected 600000 translation classes")


# The last digest of each tuple covers the independent bond checker's table
# including all five columns, translation shifts, support and match counts.
def certificates():
    for name, expected, source_digest, bonds_digest in [
        ("triangle", (1166637505392, 294879902976, 88979020992),
         "a6dd23b277b50bdf60a469252fc2de18897c31373ab7961910ac888545a07cf4",
         "33f3b5acf48099e7efee2d0099da54b4e95d4ed83b59b568cf801ea9e34d07eb"),
        ("mobile", (46655963626839540, 9055099028791680, 2839598983287344),
         "a4b5b4bd9afd863f96c563cd35d06e869f9ad8244af340161eec27264793a461",
         "71e624e0faae6b065fb36838ba01e68bdbe959054afda496194cd830b2d70ea5"),
    ]:
        data = (ROOT / "data" / f"{name}.txt.gz").read_bytes()
        require(sha256(data).hexdigest() == source_digest, f"{name} source digest")
        text = invoke(gzip.decompress(data), name)
        triple, shifts = parse(text)
        require(triple == expected, f"{name} totals")
        bonds, marker, _ = text.partition("Fine-coordinate diameter ")
        require(marker and sha256(bonds.encode("ascii")).hexdigest() == bonds_digest,
                f"{name} independent bond table")
        print("Verified", name, *triple, len(shifts), "shifts, independent bond table and packets",
              flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificates", action="store_true")
    options = parser.parse_args()
    controls()
    if options.certificates:
        certificates()
    print("PASS")
