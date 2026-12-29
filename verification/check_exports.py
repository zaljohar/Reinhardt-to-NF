"""Confirm the selected declarations actually reached both replay inputs."""
import json
from pathlib import Path

roots = set(Path('roots.txt').read_text().splitlines())
if len(roots) != 24:
    raise SystemExit("Unexpected number of selected roots")
for path in ('endpoints.ndjson', 'safe.ndjson'):
    names = {0: ''}
    theorems, axioms = set(), set()
    with open(path) as stream:
        for line in stream:
            row = json.loads(line)
            if 'in' in row:
                part = row.get('str') or row['num']
                parent = names[part['pre']]
                names[row['in']] = (parent + '.' if parent else '') + str(part.get('str', part.get('i')))
            if 'thm' in row:
                theorems.add(names[row['thm']['name']])
            if 'axiom' in row:
                axioms.add(names[row['axiom']['name']])
    if roots - theorems:
        raise SystemExit(f'{path} missing {roots - theorems}')
    if axioms != {'Classical.choice', 'propext', 'Quot.sound'}:
        raise SystemExit(f'{path} unexpected axioms {axioms}')
    print(path, len(roots), 'selected theorem roots present', sorted(axioms))
    for name in sorted(roots):
        print('  ', name)
