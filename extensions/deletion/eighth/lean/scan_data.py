"""Generate untrusted hints for the Lean checker, with the Python preprint verifier."""
from pathlib import Path
import sys
import json
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import check as c

inv = json.loads(Path(c.__file__).with_name('invariant.json').read_text())
print('import Injection\nnamespace Packing.Scan')
print('def cert : List (Nat × Nat) :=', [tuple(row) for row in inv['states']])
print('def decode (n v : Nat) : Word := (List.range n).map fun i => v.testBit i')
print('structure Case where\n  n : Nat\n  before : List Word\n  after : List Word\n  extra : List Word\n  rows : List (Word × Nat)')
for name,m,cols in [('entry',24,range(2,9)),('step',26,[9]),('even',24,range(9,12)),('odd',25,range(9,13))]:
    n=m-8
    def tags(i):
        return list(map(c.bits_from_tuple,c.decode_tag_list(inv['outputs'],i,m)))
    pre=[] if name=='entry' else tags(8)
    post=tags(cols[-1]) if name in ('entry','step') else []
    _,words,_=c.make_columns(m,n,cols,pre+post)
    extra=sorted(set(words)-set(post))
    ds=post+extra
    print(f'def {name} : Case where\n  n := {n}')
    for k,v in [('before',pre),('after',post),('extra',extra)]:
        print(f'  {k} := {v}.map (decode {n-1})')
    rows=[]
    for r in cols:
        groups=c.column_groups_raw(m,n,r)
        for p,i,j,_ in groups:
            rows.append((c.bits_from_tuple(p+(i,j)),(1<<len(ds))-1))
        rows[-1]=(rows[-1][0],c.retention_mask(ds,m,r))
    print('  rows := ['+',\n    '.join(f'(decode {m} {z}, {k})' for z,k in rows)+']')
print('end Packing.Scan')
