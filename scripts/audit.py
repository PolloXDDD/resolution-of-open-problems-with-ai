"""Check that the transcript covers all named project theorems."""
from pathlib import Path
import re

files = sorted(p for p in Path('.').rglob('*.lean') if '.lake' not in p.parts)
source = '\n'.join(p.read_text() for p in files)
if re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b', source):
    raise SystemExit("Unexpected proof escape or declaration")
names = re.findall(r'^\s*(?:theorem|lemma)\s+([\w.\']+)', source, re.M)
out = Path('.lake/audit.txt').read_text()
audited = re.findall(r"'([^']+)' (?:depends on axioms|does not depend on any axioms)", out)
if not names or sorted(names) != sorted(n.split('.')[-1] for n in audited):
    raise SystemExit(f'Unexpected audit coverage {names!r} vs {audited!r}')
for line in out.splitlines():
    if 'does not depend on any axioms' in line:
        continue
    m = re.fullmatch(r"'[^']+' depends on axioms: \[([^\]]*)\]", line)
    if not m or set(m[1].split(', ')) - {'propext', 'Classical.choice', 'Quot.sound'}:
        raise SystemExit(f'Unexpected audit output {line}')
print(f'Checked dependencies of {len(names)} theorems.')
