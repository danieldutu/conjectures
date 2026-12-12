"""Cross-check with the existing pinwheel solver. Run at the repository root."""
if not __debug__:
    raise SystemExit("Run with assertions enabled.")

import json, sys
from pathlib import Path
from itertools import combinations_with_replacement
sys.path.insert(0,'pinwheel')
from core import wildcard_witness, find_cycle

data=json.loads(Path(__file__).with_name('data.json').read_text())
yes=[tuple(p) for p,w in data['words']]
no=[tuple(p) for p in data['no']]
for p,w in data['words']:
    for a,d in zip('ABCDEF',p+[36]):
        slots=[i for i,x in enumerate(w) if a==x]
        gaps=[v-u for u,v in zip(slots,slots[1:]+[len(w)+slots[0]])]
        assert max(gaps)<=d
    assert w.count('F')==1
for p in no:
    assert wildcard_witness(tuple(x for x in p if x!=36)) is None
assert find_cycle((3,4,5,20,22,35)) is None
def below(a,b):
    return all(x<=y for x,y in zip(a,b))
for s in (yes,no):
    assert all(not below(x,y) for x in s for y in s if x!=y)
# Split the whole domain by removing the upsets of generated witnesses.
boxes=[(36,)*5]
for x in yes:
    new=set()
    for b in boxes:
        if not below(x,b):
            new.add(b)
        else:
            for j in range(5):
                new.add(tuple(min(x[j]-1,z) for z in b[:j+1])+b[j+1:])
    boxes=[p for p in new if not any(below(p,y) for y in new if y!=p)]
assert sorted(boxes)==sorted(no)
print('Independent check passed. SCC exclusions, ordinary DFS at 35, cyclic gaps and exact dual antichains.')
