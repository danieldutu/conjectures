"""Finite equalities for the sixth cutoff, using the project's column argument."""
from functools import lru_cache

@lru_cache(None)
def cut(x,L):
    return {tuple(u-(u>i) for u in x if i!=u) for i in range(1,L+1)}

def scan(m,prefixes,start):
    n=m-6
    offset=max(map(sum,prefixes))+2
    top=max(p[-1] for p in prefixes if p)
    states={(0,0)}
    index={}
    def bits(S):
        return sum(1<<index.setdefault(x,len(index)) for x in S)
    cuts={}
    for i in range(2,(m+1)//2):
        for P in prefixes:
            if i<=(P[-1] if P else 4):continue
            j=m-i-sum(P)
            if j<=i:continue
            g=P+(i,j)
            opts=[(0,bits(cut(w,n))) for w in cut(g,m) if len(w)>=2 and w[-1]<=n]+[(1,0)]
            states={(e+h,u|v) for h,v in opts for e,u in states
                    if e+h<=2 and not u&v}
        keep=bits(x for x in index if all(a<=top or i-1<=a<=m-i-1 for a in x))
        states={(e,v&keep) for e,v in states}
        if i>=start and m-2*i>=offset+1:
            names={a:a for a in range(1,top+1)}
            names.update({i-1:top+1,i:top+2})
            names.update({m-i-k:-k for k in range(1,offset+1)})
            order=list(index)
            def unpack(mask):
                while mask:
                    bit=mask&-mask
                    yield tuple(names[a] for a in order[bit.bit_length()-1])
                    mask-=bit
            cuts[m,i]={(e,frozenset(unpack(mask))) for e,mask in states}
            assert len(cuts[m,i])==len(states)
    return cuts,len(states)

def run():
    if not __debug__:raise SystemExit('Enable assertions')
    pp,start=((),(1,),(2,),(1,2)),9
    base=2*start+max(map(sum,pp))+3
    cuts={}
    survivors=[]
    for m in range(11,base+3):
        sets,num=scan(m,pp,start)
        print('prefixes',len(pp),'m',m,'terminal',num,flush=True)
        cuts.update(sets)
        if num:survivors.append(m)
    ref=cuts[base,start]
    print('cuts',[(k,len(v),len(v^ref)) for k,v in cuts.items()],'survivors',survivors,flush=True)
    assert not survivors and len(ref)==61 and all(v==ref for v in cuts.values())
    assert set(cuts)=={(24,9),(25,9),(26,9),(26,10)}
    print("PASS for all n >= 5 assuming the column induction")

if __name__=="__main__":
    run()
