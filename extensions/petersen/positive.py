"""Small positive lengths on Petersen. Python 3.9+, assertions required."""
from math import comb
import sys
sys.path.insert(0,'extensions/petersen')
import verify as v

BITS=20
MASK=(1<<BITS)-1
assert comb(29,6)<=MASK
def fields(z):
    return tuple((z>>(BITS*j))&MASK for j in range(4))

def main():
    if not __debug__: raise RuntimeError('Assertions required')
    binary=[0]*v.SIZE
    for j,row in enumerate(v.polynomials(v.P)):
        for mask,f in enumerate(row):
            a=f%v.RADIX
            assert a<=MASK
            binary[mask]+=a<<(BITS*j)
    assert fields(binary[0])==(445,1230,2172,2000)
    # Extra lengths relative to one. Unmarked edges have extra zero.
    def example(label,second,first):
        def index(edge):
            a,b=edge.split('|')
            i,j=sorted(v.PAIRS.index(tuple(map(int,p))) for p in (a,b))
            return v.P.index((i,j))
        A=[1<<index(e) for e in second.split()]
        mask=sum(A)+sum(1<<index(e) for e in first.split())
        assert v.POP[mask]+len(A)==9
        def value(s,bits):
            if not bits: return binary[s]
            return 2*value(s,bits[1:])-value(s^bits[0],bits[1:])
        print(label, fields(value(mask,A)))
    example('two long paths','01|23 03|14','02|34 04|12 04|13 12|34 13|24')
    example('one long path','01|23','02|14 02|34 03|14 04|12 04|13 12|34 13|24')
    count=[0]*15
    reps=[0]*15
    top=[[-1]*4 for _ in range(15)]
    arg=[[None]*4 for _ in range(15)]
    seen=set()
    for S in range(1, v.SIZE-1):
        if S in seen: continue
        images=v.orbit(S)
        assert S in images and not images.intersection(seen)
        seen.update(images)
        weight=len(images)
        population=v.POP[S]
        bits=[1<<i for i in range(15) if (S>>i)&1]
        # prefix is a list of (bit, extra length) with extra >=2.
        prefix=[]
        def eval_at(mask,j):
            if not j: return binary[mask]
            bit,x=prefix[j-1]
            a=eval_at(mask,j-1)
            return a+(x-1)*(a-eval_at(mask^bit,j-1))
        def walk(start,r,z):
            if r==14:return
            for i in range(start,population):
                bit=bits[i]
                slope=z-eval_at(S^bit,len(prefix))
                for d in range(1,15-r):
                    u=r+d
                    val=z+d*slope
                    count[u]+=weight
                    reps[u]+=1
                    cur=top[u]
                    for j in range(4):
                        a=(val>>(BITS*j))&MASK
                        if a>cur[j]:
                            cur[j]=a
                            arg[u][j]=(S,tuple(prefix+[(bit,1+d)]))
                    if u<14 and i+1<population:
                        prefix.append((bit,1+d))
                        walk(i+1,u,val)
                        prefix.pop()
        walk(0,population,binary[S])
    assert len(seen)==v.SIZE-2
    for r in range(2,15):
        assert count[r]==comb(14+r,r)-comb(15,r)
        W=fields(binary[v.A[r]])
        dif=tuple(w-h for w,h in zip(W,top[r]))
        assert min(dif)>0
        if r==9: assert dif==(18,142,592,1166)
        print('m',r+15,'labelled',count[r],'tested',reps[r],'A',W,'maxima',top[r],'gaps',dif,'tree witness',arg[r][3],flush=True)
    assert sum(count)==77525993 and sum(reps)==881817
    assert [min(fields(binary[v.A[r]])[j]-top[r][j] for r in range(2,15)) for j in range(4)]==[13,74,224,320]
    print('total',sum(count),'tested',sum(reps),'min gaps',[min(fields(binary[v.A[r]])[j]-top[r][j] for r in range(2,15)) for j in range(4)])
if __name__=='__main__': main()
