"""Exact checks for conditionally chosen one- and two-letter blocks."""
if not __debug__:
    raise SystemExit("Run with assertions enabled.")

import sys
from pathlib import Path
from math import prod
from fractions import Fraction
sys.path.insert(0,str(Path('seven').resolve()))
import check

def certify(n):
    count=0
    peak=0
    largest=0
    bound=1522**n
    for A in check.small(n):
        count+=1
        largest=max(largest,len(A))
        W=[[(j,prod(check.B[i-k] for i,k in zip(x,y))) for j,y in enumerate(A)] for x in A]
        v=[1]*len(A)
        for t in range(65):
            u=[sum(w*v[j] for j,w in row) for row in W]
            if all(a<=bound*b for a,b in zip(u,v)):
                break
            v=u
        else: raise ValueError(('failed',A))
        peak=max(peak,t)
    print(n,count,largest,peak,flush=True)
    assert (count,largest)=={1:(3,3),2:(15113,10)}[n]

if __name__=='__main__':
    if not __debug__: raise SystemExit('Enable assertions')
    check.constants()
    for n in (1,2): certify(n)
    assert 1001*1522 <= 1000*1524
    for u,v in [(1524, Fraction(317,100)),(1575,Fraction(83,25))]:
        a=2*802**2*u**30*v/1570**32
        print(u,'relative squared cost',float(a),'effective constant',1570*float(a)**(1/32))
    print('PASS')

def endpoint():
    cells={0:{0,1},1:{0,2},-1:{1,3},2:{2},-2:{3}}
    weights=[500000,500000,802**2-500000,802**2-500000]
    for i,box in cells.items():
        assert sum(weights[q] for q in box)>=check.B[i]**2
        for j,other in cells.items():
            if (i-j)%7 in (2,3,4,5): assert box.isdisjoint(other)
    assert sum(weights)==2*802**2
    assert 317**2>10*100**2
    A=Fraction(sum(weights)*1524**30*317,100*1570**32)
    B=Fraction(sum(weights)*1575**30*83,25*1570**32)
    assert A<1<B and A**5*B**3<1
    assert A*1570**32<1552**32
    assert Fraction(1547,1570)**(32*7)*B**5<1
    assert Fraction(1532,1570)**(32*5)*B**6<1
    assert check.BEST[1]<1532**32
    print('PASS: adaptive 5t <= 3m, fixed 1547 prefix 7t <= 5m, fixed 1532 prefix 5t <= 6m')

if __name__=='__main__':endpoint()
