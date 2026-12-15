"""Generate untrusted hints. All indices and inequalities are checked in Lean."""
import itertools as it
import json
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import lower

source = Path(__file__).resolve().parent.parent
base = Path.cwd()
def read(name):
    return json.loads((source / (name + '.json')).read_text())

data = read('direct81')
def enc(n, size=4):
    assert 0 <= n < 64**size
    return ''.join(chr(48 + ((n >> (6*i)) & 63)) for i in range(size))

def expand(q, L):
    groups = [list(g) for k,g in it.groupby(range(len(q)), q.__getitem__)]
    perms = [sum(p, ()) for p in it.product(*(it.permutations(g) for g in groups))]
    for layer in L:
        yield sorted({tuple(x[i] for i in p) for x in layer for p in perms})

def frontier():
    F = {lower.START_KEY: (lower.START_PAIR,)}
    while F:
        yield [k+p for k,ps in F.items() for p in ps]
        F = lower.next_layer(F)

def lookup(rows, q):
    if not rows:
        return lambda z: None
    bits = [[0]*a for a in q]
    for j,x in enumerate(rows):
        for i,b in enumerate(x):
            bits[i][b] |= 1<<j
    for t in bits:
        for i in range(1,len(t)):
            t[i] |= t[i-1]
    def find(z):
        live = -1
        for t,b in zip(bits,z):
            live &= t[b]
        assert live
        return (live & -live).bit_length()-1
    return find

def emit(out,q,rows,offset,rank,local,after):
    for x in rows:
        s = ''.join(chr(33+a) for a in x+(0,)*(7-len(x))) + enc(rank,2)
        for i in range(7):
            z = tuple(0 if i==j else b+1 for j,b in enumerate(x))
            if any(a>=b for a,b in zip(z,q)):
                s += enc(0)
            elif i>=len(q) or len(q)==7:
                s += enc(offset + len(rows) + after(z))
            else:
                s += enc(offset + local(z))
        out.write(s)
    return offset+len(rows)

def negatives():
    with (base/'rows.txt').open('w') as out, (base/'blocks.txt').open('w') as blocks:
        start = 0
        for q,L in data['negative'] + [(lower.DEADLINES,None)]:
            if L is None:
                layers = frontier()
                rank = 255
            else:
                layers = expand(q,L)
                rank = len(L)
            rows = next(layers)
            offset = 0
            local = lookup(rows,q)
            while rows:
                nxt = next(layers,[])
                after = lookup(nxt,q)
                offset = emit(out,q,rows,offset,rank,local,after)
                rows,local,rank = nxt,after,rank-1
            assert rank==0
            blocks.write(''.join(chr(33+a) for a in list(q)+[0]*(7-len(q)))+enc(start)+enc(offset))
            start += offset
        print(start,'ranked rows')


def coverage():
    words = {}
    for w in data['words'] + data['extra80'] + read('extra78') + read('words72'):
        pairs = sorted((max(map(len,(w+w).split(c)))+1,c) for c in 'ABCDEFG')
        gaps, chars = zip(*pairs)
        if gaps[-1] <= 72 or w == data['sharp']:
            words[gaps] = ''.join(str(chars.index(c)) for c in w)
    sharp = (3,5,7,7,17,53,81)
    ws = [sharp] + [v for v in words if v != sharp]
    ns = [tuple(q)+(81,)*(6-len(q)) for q,_ in data['negative']]
    s = ''
    with (base/'words.txt').open('w') as f:
        for v in ws:
            f.write(''.join(chr(33+x) for x in v)+enc(len(s))+enc(len(words[v])))
            s += words[v]
    (base/'cycles.txt').write_text(s)
    nodes = []
    def visit(lo,hi,W,N,depth):
        idx = len(nodes)
        nodes.append(None)
        for j in W:
            if j and all(a<=b for a,b in zip(ws[j],lo)):
                nodes[idx] = 'P'+enc(j)+enc(0)
                return idx
        for j in N:
            if all(a<=b for a,b in zip(hi,ns[j])):
                nodes[idx] = 'N'+enc(j)+enc(0)
                return idx
        if lo==hi==sharp[:6]:
            nodes[idx] = 'E'+enc(0)*2
            return idx
        # Bisect on a relevant coordinate of a feasible word.
        assert depth < 120 and W, (lo,hi)
        j = min(W,key=lambda j:sum(x>y for x,y in zip(ws[j],lo)))
        if j==0 and lo==sharp[:6]:
            i = next(i for i in range(6) if hi[i]>lo[i])
            b = lo[i]+1
        else:
            i = max((i for i in range(6) if ws[j][i]>lo[i]),key=lambda i:ws[j][i]-lo[i])
            b = ws[j][i]
        left = tuple(min(x,b-1) if k<=i else x for k,x in enumerate(hi))
        right = tuple(max(x,b) if k>=i else x for k,x in enumerate(lo))
        visit(lo,left,[j for j in W if all(x<=y for x,y in zip(ws[j],left))],N,depth+1)
        r = visit(right,hi,W,[j for j in N if all(x<=y for x,y in zip(right,ns[j]))],depth+1)
        nodes[idx] = str(i)+enc(b)+enc(r)
        return idx
    visit((1,)*6,(81,)*6,list(range(len(ws))),list(range(len(ns))),0)
    print(len(ws),'words',len(nodes),'nodes')
    (base/'tree.txt').write_text(''.join(nodes))

if __name__=='__main__':
    coverage()
    negatives()
