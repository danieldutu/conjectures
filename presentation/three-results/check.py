"""Reproduce the finite examples in the film. Python 3.9+, no dependencies."""
from itertools import permutations, product
from collections import Counter

# Encode binary vectors as masks. Addition is XOR.
s = [1, 2, 4, 8, 15]
e = [s[i] ^ s[(i+1)%5] for i in range(5)]
rows = {e[0]: (0, [0]), 0: (3, s), s[4]: (5, range(16))}
for i in range(1, 5):
    rows[e[i]] = (1, [0, e[i] ^ e[0]])
for i in range(5):
    a,b,c = (e[(i+j)%5] for j in range(3))
    rows[a^b^c] = (2, [0,a^b,a^c,b^c])
for i in range(4):
    rows[s[i]] = (4, [0,s[i]] + [a^b for a in s if a != s[i]
                                  for b in s if b != s[i] and a < b])
points = {}
for p,(rank,offsets) in rows.items():
    for u in offsets:
        point = tuple(((p >> i)&1) + 2*((u >> i)&1) for i in range(4))
        points[point] = rank
assert Counter(points.values()) == dict(enumerate([1,8,20,5,32,16]))
for x,y,z in product(points, repeat=3):
    if all((a+c-2*b)%4 == 0 for a,b,c in zip(x,y,z)):
        assert points[x] == points[z]
        assert points[y] == points[x] if x == z else points[y] < points[x]
print("82 points, all ordered triples checked")

signals = []
for rows3 in [((0,10,8),(4,12,2),(6,15,9)), ((0,8,10),(2,12,4),(5,14,11)),
              ((2,4,12),(0,10,8),(5,11,14)), ((4,2,12),(0,8,10),(6,9,15))]:
    x = [0]*21
    for i, row in zip([0,1,3],rows3):
        x[i::7] = row
    assert sum(bool(a) for a in x) == 8
    for old in signals:
        assert all([x[(b+d*j)%21] for j in range(21)] != old
                   for b in range(21) for d in (-1,1))
    signals.append(x)
assert len({tuple(sum(a*x[(j+k)%21] for j,a in enumerate(x)) for k in range(21))
            for x in signals}) == 1
print("Four inequivalent signals, identical cyclic autocorrelations")

people = range(4)
order = ['2341','3142','4123','1324']
def prefers(i,j,k):
    return order[i].index(str(j+1)) < order[i].index(str(k+1))
def stable(p):
    return not any(prefers(i,j,p[i]) and prefers(j,i,p.index(j))
                   for i in people for j in people)
double = {p for p in permutations(people) if stable(p)}
room = {p for p in double if all(p[i]!=i and p[p[i]]==i for i in people)}
assert room == {(1,0,3,2)}
assert double == room | {(1,2,3,0),(3,0,1,2)}
print("One stable roommate pairing, three stable matches in the double")
