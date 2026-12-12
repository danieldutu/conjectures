"""Independent finite certificate for the sharp six-task deadline cap."""
from pathlib import Path
from itertools import combinations_with_replacement
from math import comb
import json

def impossible(periods, erase):
    # Exact reachable age graph. Label wildcard edges 1, all others 0.
    # In the no-erasure test label every edge 1 to detect any cycle.
    start = (0,)*len(periods)
    states = [start]
    index = {start: 0}
    reverse = [[]]
    for j, state in enumerate(states):
        up = [a+1 for a in state]
        for task in range(len(up) + int(erase)):
            new = up.copy()
            dot = task == len(up)
            if not dot:
                new[task] = 0
            if any(a >= p for a, p in zip(new, periods)):
                continue
            key = tuple(new)
            if key not in index:
                index[key] = len(states)
                states.append(key)
                reverse.append([])
            reverse[index[key]].append((j, int(dot or not erase)))
    # Longest number of marked edges achievable from each state.
    # A finite rank checked on every edge excludes any marked cycle.
    rank = [0]*len(states)
    if erase:
        todo = list(range(len(states)))
        while todo:
            i = todo.pop()
            for j, mark in reverse[i]:
                if rank[j] < rank[i] + mark:
                    rank[j] = rank[i] + mark
                    assert rank[j] <= 100, ('unexpected long path', periods)
                    todo.append(j)
    else:
        # Topological elimination for the ordinary 35 test
        out = [0]*len(states)
        for row in reverse:
            for j, mark in row:
                out[j] += 1
        todo = [i for i, count in enumerate(out) if not count]
        while todo:
            i = todo.pop()
            for j, mark in reverse[i]:
                rank[j] = max(rank[j], rank[i] + mark)
                out[j] -= 1
                if out[j] == 0:
                    todo.append(j)
        assert not any(out), periods
    assert all(rank[j] >= rank[i]+mark for i,row in enumerate(reverse) for j,mark in row)
    return len(states), max(rank)

def test():
    assert __debug__
    data = json.loads(Path(__file__).with_name('data.json').read_text())
    yes = [tuple(p) for p,w in data['words']]
    no = [tuple(p) for p in data['no']]
    assert len(set(yes)) == len(yes) == 76 and len(set(no)) == len(no) == 69
    assert all(len(p)==5 and min(p)>=1 and max(p)<=36 and tuple(sorted(p))==p for p in yes+no)
    for p,w in data['words']:
        assert set(w) == set('ABCDEF') and len(w)<=36
        for c,d in zip('ABCDEF',p+[36]):
            # Includes all windows crossing the join.
            assert all(c in (w*7)[j:j+d] for j in range(len(w)))
    print('All witness words pass, maximum length',max(len(w) for p,w in data['words']), flush=True)
    total=0
    worst=0
    for p in no:
        count,bound=impossible(tuple(x for x in p if x<36), True)
        total+=count
        worst=max(worst,bound)
    print('Negative states',total,'maximum wildcard rank',worst,flush=True)
    # For each sorted quadruple, compute the covered intervals for slot five.
    pos=neg=0
    for a,b,c,d in combinations_with_replacement(range(1,37),4):
        lo=min((v for i,j,k,l,v in yes if i<=a and j<=b and k<=c and l<=d),default=37)
        hi=max((v for i,j,k,l,v in no if i>=a and j>=b and k>=c and l>=d),default=0)
        assert max(lo,d)==max(hi+1,d), (a,b,c,d,lo,hi)
        pos+=37-max(d,lo)
        neg+=max(0,hi+1-d)
    assert pos+neg==comb(40,5)
    print('Covered',pos+neg,'positive',pos,'negative',neg,flush=True)
    p=(3,4,5,20,22)
    assert p in yes
    print('35 fails for this prefix, states and maximal path length',impossible(p+(35,),False))
    print('PASS')
if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions')
    test()
