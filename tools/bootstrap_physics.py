#!/usr/bin/env python3
"""Prepare the locked Lean dependency tree on x86_64 Linux for tools/physics.py.

From the repository root, with Lean and Lake 4.24.0 already on PATH, run

    python3 -B tools/bootstrap_physics.py .lake/plateau
    python3 -B tools/physics.py .lake/plateau/lean --with-witnesses

Use a fresh location for each run. The second command also needs both
standalone evaluation proofs. This script only prepares the dependencies.
"""
from pathlib import Path
import hashlib, json, os, re, subprocess, sys

PLATEAU = "134660152fe7447650a9f17acf45048b853a271c"
LOCK_SHA256 = "99705267b54667aad5fabc1f3f61d87f0a2155657088b2ba85c3026ab2928426"
LEANTAR = "https://github.com/digama0/leangz/releases/download/v0.1.15/leantar-v0.1.15-x86_64-unknown-linux-musl.tar.gz"
ARCHIVES = {
    "leantar": "87ea796fb4a6cc9a7b7548b392ba19e7da509324ecced9579692fe299d1516df",
    "plateau": "276338df79cd480fb714956df411983ccbb745d1a2a6446ae4b05cbce98cabdf",
    "mathlib": "58274ab9ab85211e49cfa88eb84f17dee5e2d62623893549eef076ef9472103d",
    "plausible": "54ab9e6fe721d4141ed46a903df14145bb7533f44483426fb9de4adc5d789e68",
    "LeanSearchClient": "5b97f91773b2945fd4c43f8ca0c6b32754c5816667f8ec178c71147db020d301",
    "importGraph": "b216ff5172958eb6497b28c441669828defa3c79dec9cd09b7768773dfc97e3c",
    "proofwidgets": "6fd87d355d3cfb0d0987e81fe3204d46e9be0447c29a9aa81205230116de4189",
    "aesop": "97bebc7ed44a940534247ff10aac5dfb18cd90c7ef56bf9c7a4568e6958e51eb",
    "Qq": "a089b7f4ec6faed6015fabdb3531b4a321d3b67c6b3535ed7144366109d52cae",
    "batteries": "6ac1b77ec2ad35e5f3f28486082ca3406a4048cd42c18a1ea5508ce102e09b4e",
    "Cli": "465f91b6825022c9242fb3bf0b8f80394e6396109e442423534027610a6aaedd",
}

# Use Mathlib's own hashing code. No UI release, repository metadata or
# full Mathlib build is needed when compiling the upstream Lean files directly.
SELECT = r'''import Cache.Hashing
open Cache IO Hashing System
def main (args : List String) : IO Unit := CacheM.run do
  let refs ← parseArgs ("get" :: args)
  if refs.isEmpty then throw <| IO.userError "no modules selected"
  let memo ← (·.2) <$> StateT.run (refs.toArray.mapM fun ⟨k, v⟩ => getHash k v) { rootHash := ← getRootHash }
  let hashes ← memo.filterByRootModules refs.keys
  IO.println s!"Requested {refs.size} modules, closure size {hashes.size}."
  let text := hashes.toArray.foldl (init := "") fun out ⟨mod, h⟩ => out ++ s!"{mod}\t{h.asLTar}\n"
  IO.FS.writeFile "../mathcache.tsv" text
'''

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def run(args, cwd, **kwargs):
    return subprocess.run(args, cwd=cwd, check=True, text=True, **kwargs)

def fetch(work, name, url, destination, *members):
    print("Fetching", name, url, flush=True)
    arc = work / (name + ".tar.gz")
    run(["curl", "-fsSL", "--retry", "4", "--connect-timeout", "30",
         "--max-time", "600", "-o", str(arc), url], work)
    if sha(arc) != ARCHIVES[name]:
        raise SystemExit(f"Unexpected archive digest for {name}")
    destination.mkdir(parents=True, exist_ok=True)
    run(["tar", "-xzf", str(arc), "--strip-components=1",
         "-C", str(destination), *members], work)

def verify_sources(root, up):
    files = (root / "records/upstream-sources.sha256").read_text().splitlines()
    for line in files:
        digest, name = line.split("  ")
        if sha(up / name) != digest:
            raise SystemExit("Upstream mismatch for " + name)
    if len(files) != 158 or (root / "lean-toolchain").read_bytes() != (up / "lean-toolchain").read_bytes():
        raise SystemExit("Incomplete upstream source manifest or different toolchain")
    print("Verified 156 upstream modules, Lake configuration and toolchain.", flush=True)

def resolve_packages(work, up):
    manifest = up / "lake-manifest.json"
    if sha(manifest) != LOCK_SHA256:
        raise SystemExit("Upstream lock file differs from the pinned revision")
    (work / "pinned-lock.json").write_bytes(manifest.read_bytes())
    config = json.loads(manifest.read_text())
    for package in config["packages"]:
        name = package["name"]
        repo = package["url"].removesuffix(".git").removeprefix("https://github.com/")
        url = f"https://codeload.github.com/{repo}/tar.gz/{package['rev']}"
        dest = up / ".lake/packages" / name
        fetch(work, name, url, dest)
        package.update(type="path", dir=str(dest.relative_to(up)))
        for key in ("rev", "url", "subDir", "inputRev"):
            del package[key]
    # Only the temporary downstream lock changes. Mathlib's lock is a cache input.
    manifest.write_text(json.dumps(config, indent=2) + "\n")

def dependency_order(root, up):
    visited, direct, order = set(), set(), []
    def visit(name):
        if name in visited:
            return
        visited.add(name)
        if name.startswith("Mathlib."):
            direct.add(name)
            return
        if name.startswith(("Kagome.Certificate.", "Kagome.Fixed.")):
            return
        rel = Path(*name.split(".")).with_suffix(".lean")
        extension = root / "physics" / rel
        src = extension if extension.is_file() else up / rel
        for dep in re.findall(r"^import\s+([\w.]+)", src.read_text(), re.M):
            visit(dep)
        if src != extension:
            order.append(name)
    for top in ("Kagome.Endpoint.Realize", "Kagome.Endpoint.TwoSided",
                "Audit", "LimitAudit", "RateAudit", "PacketAudit"):
        visit(top)
    if len(order) != 156 or len(direct) != 38:
        raise SystemExit(f"Unexpected dependency graph, {len(order)} upstream and {len(direct)} direct imports")
    return order, sorted(direct)

def select_cache(work, up, direct):
    tools = work / "cachetool"
    (tools / "Cache").mkdir(parents=True)
    packages = up / ".lake/packages"
    env = dict(os.environ, LEAN_PATH=str(tools),
               LEAN_SRC_PATH=os.pathsep.join(map(str, sorted(packages.iterdir()))))
    for name in ("Lean", "IO", "Hashing"):
        run(["lean", "-j1", "-o", str(tools / "Cache" / (name + ".olean")),
             "Cache/" + name + ".lean"], packages / "mathlib", env=env)
    selector = work / "SelectCache.lean"
    selector.write_text(SELECT)
    run(["lean", "-j1", "--run", str(selector), *direct], up, env=env)

def cache_files(work):
    modules = dict(line.split() for line in (work / "mathcache.tsv").read_text().splitlines())
    if len(modules) != 2283 or not all(re.fullmatch(r"[0-9a-f]{16}\.ltar", f) for f in modules.values()):
        raise SystemExit(f"Unexpected Mathlib dependency closure, {len(modules)} files")
    return modules

def get_cache(work, up, modules):
    cache = work / "cache"
    fetch(work, "leantar", LEANTAR, cache)
    cfg = cache / "curl.cfg"
    cfg.write_text("".join(f'url = "https://lakecache.blob.core.windows.net/mathlib4/f/{f}"\n'
                           f'output = "{f}"\n' for f in modules.values()))
    print(f"Fetching {len(modules)} Mathlib cache objects.", flush=True)
    run(["curl", "-fsS", "--parallel", "--parallel-max", "24", "--retry", "5",
         "--connect-timeout", "30", "--max-time", "180", "--config", str(cfg)], cache)
    files = []
    for mod, name in modules.items():
        path = cache / name
        if not path.is_file() or not path.stat().st_size:
            raise SystemExit("Missing cache file for " + mod)
        files.append({"file": str(path), "base": ".lake/packages/mathlib"}
                     if mod.startswith("Mathlib.") else str(path))
    run([str(cache / "leantar"), "-x", "--jobs", "1", "-j", "-"], up, input=json.dumps(files))

def compile_upstream(up, order):
    paths = run(["lake", "env", "printenv", "LEAN_PATH"], up, capture_output=True).stdout.strip()
    if not paths:
        raise SystemExit("Missing Lake search path")
    env = dict(os.environ, LEAN_PATH=paths)
    for i, name in enumerate(order, 1):
        print(f"Checking upstream {i}/{len(order)} {name}", flush=True)
        rel = Path(*name.split("."))
        out = up / ".lake/build/lib/lean" / rel.with_suffix(".olean")
        out.parent.mkdir(parents=True, exist_ok=True)
        run(["lean", "-j1", "-o", str(out), str(rel.with_suffix(".lean"))], up, env=env)

def main():
    if len(sys.argv) != 2:
        raise SystemExit("Usage: python3 -B tools/bootstrap_physics.py .lake/plateau")
    root = Path(__file__).resolve().parent.parent
    work = Path(sys.argv[1]).resolve()
    if work.exists() and any(work.iterdir()):
        raise SystemExit("Choose a fresh directory for the pinned build")
    work.mkdir(parents=True, exist_ok=True)
    up = work / "lean"
    os.environ.setdefault("LEAN_NUM_THREADS", "1")
    print(run(["lean", "--version"], root, capture_output=True).stdout.strip(), flush=True)
    fetch(work, "plateau", f"https://codeload.github.com/DiscreteAlias/kagome-plateau/tar.gz/{PLATEAU}",
          work, f"kagome-plateau-{PLATEAU}/lean/")
    verify_sources(root, up)
    resolve_packages(work, up)
    order, direct = dependency_order(root, up)
    select_cache(work, up, direct)
    get_cache(work, up, cache_files(work))
    compile_upstream(up, order)
    print(f"Prepared physics dependencies in {up}", flush=True)

if __name__ == "__main__":
    main()
