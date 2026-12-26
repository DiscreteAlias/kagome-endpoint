"""Verify the bytes of every file shipped in this checkpoint."""
from hashlib import sha256
from pathlib import Path

root=Path(__file__).resolve().parent.parent
lines=(root/'SHA256SUMS').read_text().splitlines()
for entry in lines:
    expected,name=entry.split('  ')
    if sha256((root/name).read_bytes()).hexdigest()!=expected:
        raise SystemExit('File does not match checkpoint: '+name)
print('All',len(lines),'pinned files match.')
