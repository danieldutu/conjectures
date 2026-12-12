"""Independent finite verification by literal deletions and future conflict sets."""
if not __debug__:
    raise SystemExit("Run with assertions enabled.")

from functools import lru_cache
from itertools import combinations

@lru_cache(None)
def delete(w):
    return {w[:i]+w[i+1:] for i in range(len(w))}

def pos(s):
    return tuple(i for i,c in enumerate(s,1) if c=='1')

def direct(m,stop=None):
    n=m-7
    jobs=[]
    bits={}
    def bit(y):
        if y not in bits: bits[y]=1<<len(bits)
        return bits[y]
    for k in (2,3,4):
        for g in combinations(range(1,m+1),k):
            if sum(g)!=m or g[:-2] not in [(),(1,),(2,),(3,),(1,2),(1,3)]: continue
            if (k==2 and g[0]<6) or (stop and g[-2]>stop): continue
            label=''.join('1' if j in g else '0' for j in range(1,m+1))
            candidates=[s[:n] for s in delete(label) if s.count('1')>=2 and '1' not in s[n:]]
            balls={sum(bit(y) for y in delete(s)) for s in candidates}
            jobs.append((g[-2],len(balls),g,balls))
    jobs.sort()
    retain=0
    if stop:
        mapped={}
        for y,b in bits.items():
            w=pos(y)
            if all(a<=3 or stop-1<=a<=m-stop-1 for a in w):
                retain|=b
                mapped[b]=tuple(a if a<=3 else a-stop+10 if a<=stop else a-(m-stop)+20 for a in w)
        assert len(set(mapped.values()))==len(mapped)
    after=[]
    for _,_,_,balls in reversed(jobs):
        after.append(retain)
        for B in balls: retain|=B
    states={(0,0)}
    for _,_,_,balls in jobs:
        mask=after.pop()
        new=set()
        for u,miss in states:
            if miss<4: new.add((u&mask,miss+1))
            for B in balls:
                if not u&B: new.add(((u|B)&mask,miss))
        states=new
    if not stop: return len(states)
    return {(e,tuple(sorted(v for b,v in mapped.items() if b&u))) for u,e in states}

if __name__=='__main__':
    for m in range(13,32):
        assert direct(m)==0
        print(m,'terminal empty',flush=True)
    ref=direct(29,11)
    assert len(ref)==1347
    for m,i in ((30,11),(31,11),(31,12)):
        d=direct(m,i)
        print(m,i,len(d),len(d^ref))
        assert d==ref
    from cutoff7 import scan
    assert ref==scan(29)[1][11]
    print('PASS, exact match across implementations')
