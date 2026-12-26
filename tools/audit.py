"""Check the trust boundary in the recorded Lean audits or a fresh set of logs."""
from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parent.parent
default = root / "records/v3"
if len(sys.argv) not in (1, 4):
    raise SystemExit("usage: python3 tools/audit.py [replay.log columns.log full-physics.log]")
logs = list(map(Path, sys.argv[1:])) if len(sys.argv) > 1 else [
    default / f for f in ("replay.log", "columns.log", "full-physics.log")]
reports = [f.read_text() for f in logs]
std = {"propext", "Classical.choice", "Quot.sound"}
native = {"Lean.trustCompiler", "Lean.ofReduceBool"}

def require(ok, what):
    if not ok:
        raise SystemExit("Audit failure: " + what)

for report, seal in zip(reports, ("mobile decoded rows match gzip input byte for byte",
                                  "Both contraction methods and packet identities passed.",
                                  "Witness audit passed.")):
    require(seal in report, seal)
    require(not re.search(r"error:|sorryAx|declaration uses .sorry.", report), "unexpected diagnostics")
require("All physics modules and the kernel audits passed." in reports[2], "incomplete physics audit")
phys = reports[2]
order = ["Checking Kagome.Endpoint.TwoSided", "Checking Kagome.Endpoint.Realize",
         "All physics modules and the kernel audits passed.", "Checking TriangleProof",
         "Checking MobileProof", "Checking WitnessAudit", "Witness audit passed."]
require(all(s in phys for s in order) and
        all(phys.index(a) < phys.index(b) for a,b in zip(order,order[1:])), "verification order")
files = {p.stem for p in (root / "physics/Kagome/Endpoint").glob("*.lean")}
checked = re.findall(r"^Checking Kagome\.Endpoint\.(\w+)$", phys, re.M)
require(set(checked) == files and len(checked) == len(files), "physics module coverage")
for size in ("Triangle","Mobile"):
    proof = (root / ("physics/" + size + "Proof.lean")).read_text()
    imports = re.findall(r"^import (\S+)", proof, re.M)
    require(imports == ["Kagome.Endpoint.Realize","evaluations.Rows"+size,
                        "evaluations.Pairs"+size], "unexpected specialization imports " + size)
require(reports[1].count("Both computations reject ") == 6, "triangle mutation controls")
require("Direct computation rejects a repeated word" in reports[1], "duplicate control")
rx = re.compile(r"'(Kagome\.[^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")
seen = {}
kernel, compiled = [], []
for index, report in enumerate(reports):
    for name, axioms in rx.findall(report):
        require(name not in seen, "duplicate record " + name)
        deps = {v.strip() for v in axioms.split(",") if v.strip()}
        seen[name] = deps
        if name.startswith(("Kagome.Certificate.Evaluated.", "Kagome.Endpoint.Witness.")):
            require(index != 0 and native <= deps <= std | native, "unexpected dependencies " + name)
            compiled.append(name)
        else:
            require(deps <= std, "extra axiom in " + name + " " + str(deps - std))
            kernel.append(name)

sources = [root/"Audit.lean", *(root/"physics").glob("*Audit.lean"),
           *(root/"physics").glob("*Proof.lean"), *(root/"evaluations").glob("*.lean")]
checks = [s for p in sources for s in re.findall(r"^#print axioms (\S+)",p.read_text(), re.M)]
require(len(checks) == len(seen), "incomplete axiom list")
for c in checks:
    require(any(n.endswith("."+c) for n in seen), "missing result " + c)
for n in ("physical_opening","fixed_excess_lower","fixed_excess_limit","heisenberg_limit",
          "CellEnergy.split","CellGeometry.partition","CellReturn.inward","reverse_cells",
          "eventual_split","fixed_excess_rate","heisenberg_rate","Tile.realize","Tile.patch",
          "Tile.norm_exact","Tile.energy_exact","Tile.from_sheet","Tile.finite_box"):
    require("Kagome.Endpoint."+n in kernel,"missing physics result " + n)
for n in ("triangle_state","triangle_upper","triangle_xxz","mobile_state","mobile_xxz",
          "mobile_upper","mobile_fixed","mobile_eventually","triangle_cutoff",
          "mobile_short","mobile_cutoff"):
    require("Kagome.Endpoint.Witness."+n in compiled, "missing specialization " + n)
for n in ("triangle_closed","mobile_closed","triangle_blocks","mobile_blocks",
          "triangle_pair_polynomial","mobile_pair_polynomial"):
    require("Kagome.Certificate.Evaluated."+n in compiled, "missing certificate " + n)
uses = []
for base in ("Kagome","physics","evaluations"):
    for p in (root / base).rglob("*.lean"):
        src = p.read_text()
        require(not re.search(r"\b(sorry|admit|sorryAx|axiom)\b",src), "review " + str(p))
        uses.extend([p.name] * len(re.findall(r"by\s+native_decide\b",src)))
require(sorted(uses) == ["PairsMobile.lean","PairsTriangle.lean","RowsMobile.lean","RowsTriangle.lean"],
        "unexpected compiler evaluations")
print(f"{len(kernel)} audited declarations use at most the three standard Lean axioms.")
print(f"{len(compiled)} audited declarations use compiler evaluations from four source checks.")
print("Both witness sizes and both contraction methods checked. Mutation controls passed.")
print(f"All {len(files)} physics modules are covered in the recorded build.")
print("The two-sided rate and general packet construction are independent of native evaluations.")

