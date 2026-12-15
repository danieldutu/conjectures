"""Generate candidate clique partitions. Lean checks coverage and conflicts."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
import check

def groups(n):
    m=n+8
    order=sorted(check.enumerate_labels(m),key=lambda g:(g[-2],g))
    out={g:[] for g in order}
    for x in range(1<<n):
        w=tuple(i+1 for i in range(n) if (x >> i)&1)
        if sum(w)<=m:
            g=check.extension_label(w,m) if len(w)>1 else ()
            out.setdefault(g,[]).append(x)
    return list(out.values())

with open('Groups.lean','w') as f:
    print('namespace Packing\ndef hints : Array (List (List Nat)) := #[',file=f)
    print(',\n'.join(str(groups(n)) for n in range(7,16)),file=f)
    print(']\nend Packing',file=f)
