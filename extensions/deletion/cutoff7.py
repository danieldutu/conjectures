"""Finite equalities for the seventh cutoff. No dependencies."""
if not __debug__:
    raise SystemExit("Run with assertions enabled.")

from functools import lru_cache

PREFIXES=((),(1,),(2,),(1,2),(3,),(1,3))
@lru_cache(None)
def ball(s,L):
    assert s==tuple(sorted(set(s))) and all(0<u<=L for u in s)
    return frozenset(tuple(v-(v>i) for v in s if v!=i) for i in range(1,L+1))

def scan(m,limit=4):
    n=m-7
    ids={}
    def bit(y):
        return 1<<ids.setdefault(y,len(ids))
    def rename(y):
        def name(v):
            if v<=3: return v
            if i-1<=v<=i: return 10+v-i
            assert -6<=v-(m-i)<=-1
            return 20+v-(m-i)
        return tuple(map(name,y))
    states={(0,0)}
    cuts={}
    for i in range(2,(m+1)//2):
        for P in PREFIXES:
            j=m-i-sum(P)
            if i<=(P[-1] if P else 5) or i>=j: continue
            opts={sum(bit(y) for y in ball(x,n)) for x in ball(P+(i,j),m)
                  if len(x)>=2 and x[-1]<=n}
            new={(e+1,U) for e,U in states if e<limit}
            new.update((e,U|o) for e,U in states for o in opts if not U&o)
            states=new
        names={1<<idx:y for y,idx in ids.items() if all(v<=3 or i-1<=v<=m-i-1 for v in y)}
        mask=sum(names)
        states={(e,U&mask) for e,U in states}
        if i>=7 and m-2*i>=7:
            enc={k:rename(y) for k,y in names.items() if any(k&U for _,U in states)}
            assert len(set(enc.values()))==len(enc)
            cuts[i]=frozenset((e,tuple(sorted(v for k,v in enc.items() if k&U))) for e,U in states)
            assert len(cuts[i])==len(states)
    return len(states),cuts

if __name__=='__main__':
    ref=None
    for m in range(13,32):
        count,cuts=scan(m)
        print('m',m,'end',count,'cuts',[(i,len(c)) for i,c in cuts.items()],flush=True)
        assert count==0
        if m==23:
            assert len(cuts[7]^cuts[8])==2576
        if m>=29:
            if ref is None: ref=cuts[11]
            assert len(ref)==1347 and ref==cuts[11]
            print(' entry difference',len(ref^cuts[11]))
        if m==31:
            assert ref==cuts[12]
            print(' step difference',len(ref^cuts[12]))
    # Positive control at the larger omission budget.
    assert scan(13,5)[0]>0
    print('PASS')
