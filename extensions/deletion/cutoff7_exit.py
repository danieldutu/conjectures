"""Restart both ends using only the tagged literal entry set and its skip counts."""
if not __debug__:
    raise SystemExit("Run with assertions enabled.")

from cutoff7_literal import direct,delete,pos
from collections import Counter

def exit_scan(S,d):
    # Coordinates >3 are offsets from I. Leave an arbitrary long leading padding.
    I=15
    m=2*I+d
    n=m-7
    def unpack(a):
        if 1<=a<=3: return a
        if a in (9,10): return I+a-10
        assert 14<=a<=19
        return I+d+a-20
    def decode(U):
        return frozenset(tuple(map(unpack,y)) for y in U)
    states={(e,decode(U)) for e,U in S}
    assert len(states)==len(S) and Counter(e for e,U in states)==Counter(e for e,U in S)
    counts=[]
    for s in (1,2,3):
        size=0
        for P in [(),(1,),(2,),(1,2),(3,),(1,3)]:
            if 2*s+sum(P)>=d: continue
            size+=1
            g=P+(I+s,I+d-s-sum(P))
            word=''.join('1' if i in g else '0' for i in range(1,m+1))
            candidates={x for x in delete(word) if x.count('1')>=2}
            assert all(x.count('1')>=2 and '1' not in x[n:] for x in candidates)
            options={frozenset(map(pos,delete(x[:n]))) for x in candidates}
            keep={(e+1,U) for e,U in states if e<4}
            keep.update((e,U|B) for e,U in states for B in options if not U&B)
            states=keep
        counts.append(size)
        print('delta',d,'column',s,'groups',size,'states',len(states))
    assert counts=={7:[6,3,1],8:[6,5,2]}[d] and not states

S=direct(29,11)
assert len(S)==1347
print('entry',len(S),sorted(Counter(e for e,U in S).items()))
for d in (7,8): exit_scan(S,d)
print('PASS')
