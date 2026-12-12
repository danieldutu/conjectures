"""Independent boundary check by bounded path weights, using only no consecutive 6s."""
if not __debug__:
    raise SystemExit("Run with assertions enabled.")

from pathlib import Path
from ast import literal_eval
from collections import deque
from itertools import combinations_with_replacement

# Verify the necessary local constraints by exhaustive words of length <=7.
from itertools import product, permutations
p=(3,4,5)
X=(1,3,2)
Y=(2,1,3)
for a in permutations(range(1,5),3):
    if any(v>=q for v,q in zip(a,p)): continue
    if a not in (X,Y):
        assert any(sum(q-v<=t for v,q in zip(a,p))>t for t in (1,2))
        continue
    for length in range(1,8):
        for mid in product(range(3),repeat=length-1):
            b=a
            for i in mid+(3,):
                b=tuple(0 if i==j else x+1 for j,x in enumerate(b))
                if any(v>=q for v,q in zip(b,p)): break
            else:
                if b in (X,Y): assert length==6 and a==X and b==Y

data=Path(__file__).with_name('seven-words.txt').read_text().splitlines()
good=set()
for line in data:
    code,word=line.rsplit(' ',1)
    a=literal_eval(code)
    assert a==tuple(sorted(a)) and max(a)<=72 and set(word)==set('ABCDEFG')
    for ch,q in zip('ABCDEFG',p+a):
        assert all(ch in (word*(q//len(word)+2))[i:i+q] for i in range(len(word)))
    good.add(a)
assert len(good)==11
def covers(x,y): return all(a<=b for a,b in zip(x,y))
assert all(sum(covers(x,y) for x in good)==1 for y in good)
bad=set()
for a in combinations_with_replacement(range(2,37),4):
    if any(covers(x,tuple(2*v for v in a)) for x in good): continue
    if all(any(covers(x,tuple(2*(v+(j==i)) for j,v in enumerate(a))) for x in good)
           for i in range(4) if a[i]<36 and (i==3 or a[i]<a[i+1])):
        bad.add(a)

def certify(a):
    # Half slots. A 36 is erased and replaced by an unrestricted recurring mark.
    lim=tuple(v for v in a if v<36)
    wildcard=len(lim)<4
    init=(False,lim)
    queue=deque([init])
    best={init:0}
    while queue:
        s=queue.popleft()
        short,slack=s
        for d in ((4,) if short else (3,4)):
            if min(slack,default=4)<d: continue
            for j in range(len(lim)+int(wildcard)):
                r=tuple(lim[i] if i==j else v-d for i,v in enumerate(slack))
                if 0 in r: continue
                dest=(d==3,r)
                score=best[s]+int(not wildcard or j==len(lim))
                if score>best.get(dest,-1):
                    assert score<10000, ('unbounded?',a)
                    best[dest]=score
                    queue.append(dest)
    print(tuple(2*v for v in a),len(best),max(best.values()),'marks' if wildcard else 'steps')

for a in sorted(bad): certify(a)
assert len(bad)==11 and (20,28,44,72) in good
assert not any(covers(x,(20,28,44,70)) for x in good)
print('PASS',len(good),'minima',len(bad),'maximal exclusions')
