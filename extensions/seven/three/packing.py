"""Reproduce the classical upper bound of 33 for the strong cube of C7.

See Baumert et al. (1971), Theorem 4. All sets are exact bit masks.

Reduction (rederived from the two-letter maximum 10):
A 34-word three-letter code in Z7^3 slices into seven two-letter slices
V_0..V_6 (words in Z7^2).  Adjacent pairs form two-letter codes, so with
e_i = 10 - |V_i| - |V_{i+1}| >= 0 and sum e_i = 70 - 2*34 = 2.
All profiles (28 ordered ones) have |V_i| in [4,6] and some three
successive zero deficits, hence a tight four-slice chain A,B,C,D
(A U B, B U C, C U D are ten-word two-letter codes in Z7^2).
The remaining slices E,F,G have sizes e,f,g in [4,6], sum 14, and:

    E subset Allowed(D), G subset Allowed(A),
    F subset Allowed(E) intersect Allowed(G),
    e <= 10-|D|, g <= 10-|A|, e+f<=10, f+g<=10.

Completion search:
* Profile-type canonical chain selection.  Of the ten valid (p,e,f,g)
  chain completions, a reversal-closed set K of seven already meets
  every one of the 28 ordered deficit profiles (asserted below).
* Tight-edge ten-code index.  For a completion where E U F is tight
  (e+f=10), F is exactly T\\E for one of the 980 positioned ten-word
  codes T containing E.  Symmetrically for tight F U G (f+g=10).
  Every kept combo has a tight edge incident to F.  We enumerate codes
  on that side, look up their (few) tight complements F, and ask only
  whether the remaining side contains a 4-code in Allowed(F) intersect
  the opposite Allowed set.  This replaces the E x G pair products
  by dictionary lookups on a tight-edge index (built separately for
  sizes 4 and 5, then discarded) and specialized 4-clique checks.

"""
import sys
from itertools import combinations, product
from collections import Counter

if not __debug__:
    raise SystemExit("Run with assertions enabled")


def popcnt(x):
    return x.bit_count() if hasattr(x, "bit_count") else bin(x).count("1")


ALL49 = (1 << 49) - 1
WORDS2 = [(a, b) for a in range(7) for b in range(7)]

# Separation in two suffix coordinates.
SEPMASK = []
BLOCK = []
for i, (a, b) in enumerate(WORDS2):
    m = 0
    for j, (c, d) in enumerate(WORDS2):
        if i != j and ((a - c) % 7 in (2, 3, 4, 5) or
                       (b - d) % 7 in (2, 3, 4, 5)):
            m |= 1 << j
    SEPMASK.append(m)
    BLOCK.append(ALL49 ^ m)   # not separated from i, including i itself


def bits(mask):
    out = []
    while mask:
        l = mask & -mask
        out.append(l.bit_length() - 1)
        mask ^= l
    return out


def allowed_of(mask):
    forb = 0
    while mask:
        l = mask & -mask
        forb |= BLOCK[l.bit_length() - 1]
        mask ^= l
    return ALL49 & ~forb


# Specialized exact 4-clique (separated 4-set) tests in a 49-bit mask.
def has4(V, _SEP=SEPMASK):
    while V:
        l = V & -V
        V ^= l
        W = V & _SEP[l.bit_length() - 1]
        while W:
            m = W & -W
            W ^= m
            X = W & _SEP[m.bit_length() - 1]
            while X:
                p = X & -X
                X ^= p
                if X & _SEP[p.bit_length() - 1]:
                    return True
    return False


def find4(V, _SEP=SEPMASK):
    def rec(cand, need):
        if need == 0:
            return 0
        while cand:
            l = cand & -cand
            nc = (cand ^ l) & _SEP[l.bit_length() - 1]
            r = rec(nc, need - 1)
            if r is not None:
                return r | l
            cand ^= l
        return None
    return rec(V, 4)


def has_at_least4(V):
    y = V & (V - 1)
    y &= y - 1
    y &= y - 1
    return y != 0


def verify_profiles_and_combos():
    # All 28 ordered deficit profiles and all valid chain completions.
    all_combos = set()
    for p in (4, 5, 6):
        q = 10 - p
        for e in range(4, 7):
            for f in range(4, 7):
                for g in range(4, 7):
                    if (e + f + g == 14 and e <= p and g <= q and
                            e + f <= 10 and f + g <= 10):
                        all_combos.add((p, e, f, g))
    assert len(all_combos) == 10, all_combos

    K = {
        (4, 4, 6, 4), (4, 4, 5, 5),
        (5, 5, 5, 4), (5, 4, 5, 5), (5, 4, 6, 4),
        (6, 4, 6, 4), (6, 5, 5, 4),
    }
    assert len(K) == 7 and K <= all_combos
    # K is closed under chain reversal.
    for (p, e, f, g) in K:
        assert (10 - p, g, f, e) in K

    profiles = 0
    for gen in product(range(3), repeat=7):
        if sum(gen) != 2:
            continue
        profiles += 1
        d = list(gen)
        b = [10 - x for x in d]
        s0num = b[0] - b[1] + b[2] - b[3] + b[4] - b[5] + b[6]
        assert s0num % 2 == 0
        s = [s0num // 2]
        for k in range(6):
            s.append(b[k] - s[k])
        assert s[6] + s[0] == b[6]
        assert all(4 <= x <= 6 for x in s), (d, s)
        assert sum(s) == 34
        chain_combos = []
        for j in range(7):
            if (d[j] == 0 and d[(j + 1) % 7] == 0 and
                    d[(j + 2) % 7] == 0):
                combo = (s[j], s[(j + 4) % 7], s[(j + 5) % 7],
                         s[(j + 6) % 7])
                assert combo in all_combos, (d, j, combo)
                chain_combos.append(combo)
        assert chain_combos, d
        assert any(c in K for c in chain_combos), (d, s, chain_combos)
    assert profiles == 28

    # Verify the tight edges exploited by the two phases.
    for (p, e, f, g) in K:
        q = 10 - p
        d3 = p - e
        d4 = 10 - e - f
        d5 = 10 - f - g
        d6 = q - g
        assert min(d3, d4, d5, d6) >= 0
        assert d3 + d4 + d5 + d6 == 2
        if (p, e, f, g) == (4, 4, 6, 4) or p in (5, 6) and (e, f, g) == (4, 6, 4):
            # Phase F6: both E-F and F-G are tight (size 4 + 6 = 10);
            # we enumerate the size-4 side and look up size-6 F.
            assert d4 == 0 and d5 == 0 and e + f == 10 and f + g == 10
        else:
            # Phase F5: exactly the enumerated size-5 side is tight with F.
            if (p, e, f, g) in ((4, 4, 5, 5), (5, 4, 5, 5)):
                assert d5 == 0 and f + g == 10 and e == 4 and g == 5 and f == 5
            elif (p, e, f, g) in ((5, 5, 5, 4), (6, 5, 5, 4)):
                assert d4 == 0 and e + f == 10 and e == 5 and f == 5 and g == 4
            else:
                raise AssertionError((p, e, f, g))
    print("deficit_profiles=28 all_sizes_in_[4,6] zero_run_ok "
          "all_combos=10 kept_combos=7 reversal_closed_ok", flush=True)


def bk_maximal(adj, nverts):
    out = []

    def rec(r, p, x):
        if p == 0 and x == 0:
            out.append(r)
            return
        union = p | x
        pivot = -1
        best = -1
        u = union
        while u:
            l = u & -u
            i = l.bit_length() - 1
            u ^= l
            c = popcnt(p & adj[i])
            if c > best:
                best = c
                pivot = i
        cand = p & ~adj[pivot]
        while cand:
            l = cand & -cand
            v = l.bit_length() - 1
            cand ^= l
            rec(r | l, p & adj[v], x & adj[v])
            p &= ~l
            x |= l

    rec(0, (1 << nverts) - 1, 0)
    return out


def transform(mask, perm):
    out = 0
    while mask:
        l = mask & -mask
        out |= 1 << perm[l.bit_length() - 1]
        mask ^= l
    return out


def enumerate_tens_and_instances():
    neigh = [j for j in range(49) if (SEPMASK[0] >> j) & 1]
    assert len(neigh) == 40
    pos = {g: i for i, g in enumerate(neigh)}
    adj = []
    for g in neigh:
        m = 0
        for h in neigh:
            if h != g and ((SEPMASK[g] >> h) & 1):
                m |= 1 << pos[h]
        adj.append(m)
    rooted10 = []
    hist = Counter()
    nrooted = 0
    for cm in bk_maximal(adj, 40):
        nrooted += 1
        mask = 1  # root word 00
        while cm:
            l = cm & -cm
            mask |= 1 << neigh[l.bit_length() - 1]
            cm ^= l
        h = popcnt(mask)
        hist[h] += 1
        if h == 10:
            rooted10.append(mask)
    assert nrooted == 15113, nrooted
    assert max(hist) == 10, dict(hist)
    assert dict(hist) == {7: 4, 8: 1472, 9: 13437, 10: 200}, dict(hist)
    assert len(rooted10) == 200

    trans = []
    for ua in range(7):
        for ub in range(7):
            trans.append([((a + ua) % 7) * 7 + ((b + ub) % 7)
                          for (a, b) in WORDS2])
    positioned = set()
    treps = set()
    for m in rooted10:
        ts = [transform(m, perm) for perm in trans]
        positioned.update(ts)
        treps.add(min(ts))
    assert len(positioned) == 980, len(positioned)
    assert len(treps) == 20, len(treps)
    tens980 = sorted(positioned)
    for m in tens980:
        assert popcnt(m) == 10
        mm = m
        while mm:
            l = mm & -mm
            assert ((m ^ l) & BLOCK[l.bit_length() - 1]) == 0
            mm ^= l

    signed = []
    for swap in (False, True):
        for s1 in (1, -1):
            for s2 in (1, -1):
                perm = []
                for (a, b) in WORDS2:
                    cs = (b, a) if swap else (a, b)
                    perm.append((s1 * cs[0]) % 7 * 7 + (s2 * cs[1]) % 7)
                signed.append(perm)
    Gperms = []
    for sp in signed:
        for tt in trans:
            Gperms.append([tt[sp[i]] for i in range(49)])
    assert len(Gperms) == 392
    type_of = {}
    for r in sorted(treps):
        type_of[r] = min(transform(r, p) for p in Gperms)
    reps_G = sorted(set(type_of.values()))
    assert len(reps_G) == 3, len(reps_G)
    orbit_sizes = []
    for r in reps_G:
        assert r in positioned and popcnt(r) == 10
        orb = set(transform(r, p) for p in Gperms)
        orbit_sizes.append(len(orb))
    assert sorted(orbit_sizes) == [196, 392, 392], orbit_sizes
    print("tens: rooted_maximal=%d rooted10=%d positioned10=%d "
          "translation_types=%d G_types=%d orbit_sizes=%s"
          % (nrooted, len(rooted10), len(positioned), len(treps),
             len(reps_G), sorted(orbit_sizes), ),
          flush=True)

    needed = set()
    for T in reps_G:
        vals = [1 << i for i in bits(T)]
        for sz in (4, 5, 6):
            for comb in combinations(vals, sz):
                needed.add(sum(comb))
    assert len(needed) == 1799, len(needed)
    idx_by_B = {b: [] for b in needed}
    for ti, T in enumerate(tens980):
        vals = [1 << i for i in bits(T)]
        for sz in (4, 5, 6):
            for comb in combinations(vals, sz):
                B = sum(comb)
                lst = idx_by_B.get(B)
                if lst is not None:
                    lst.append(ti)
    print("index: needed_submasks=%d"
          % (len(needed)), flush=True)

    allowed_cache = {}

    def ac(m):
        v = allowed_cache.get(m)
        if v is None:
            v = allowed_of(m)
            allowed_cache[m] = v
        return v

    instances = {}
    outers_seen = set()
    chains = 0
    for T in reps_G:
        vals = [1 << i for i in bits(T)]
        for sz in (4, 5, 6):
            p = 10 - sz
            q = sz
            for comb in combinations(vals, sz):
                B = sum(comb)
                C = T ^ B
                lefts = idx_by_B[B]
                rights = idx_by_B[C]
                for tiL in lefts:
                    A = tens980[tiL] ^ B
                    AP = ac(A)
                    for tiR in rights:
                        D = tens980[tiR] ^ C
                        chains += 1
                        outers_seen.add((A << 49) | D)
                        AQ = ac(D)
                        key = (AP, AQ, p, q)
                        rev = (AQ, AP, q, p)
                        if rev < key:
                            kk = rev
                            ch = (D, C, B, A)
                        else:
                            kk = key
                            ch = (A, B, C, D)
                        if kk not in instances:
                            instances[kk] = ch
    assert chains == 85520, chains
    assert len(outers_seen) == 68912, len(outers_seen)
    assert len(instances) == 26496, len(instances)
    inst_list = [(AP, AQ, p, q, ch)
                 for (AP, AQ, p, q), ch in instances.items()]
    inst_list.sort(key=lambda r: (popcnt(r[0]) + popcnt(r[1]),
                                  r[0], r[1], r[2], r[3]))
    sum_counts = Counter()
    for AP, AQ, p, q, ch in inst_list:
        sum_counts[popcnt(AP) + popcnt(AQ)] += 1
    expected_sums = {
        14: 28, 15: 14, 16: 3, 17: 11, 18: 34, 19: 78, 20: 173,
        21: 244, 22: 467, 23: 598, 24: 951, 25: 1383, 26: 2113,
        27: 2765, 28: 2946, 29: 2952, 30: 3029, 31: 2859, 32: 2587,
        33: 1446, 34: 1009, 35: 656, 36: 121, 37: 29,
    }
    assert dict(sum_counts) == expected_sums, dict(sum_counts)
    print("instances_by_sum=%s" % (dict(sorted(sum_counts.items()))), flush=True)
    print("chains=%d distinct_outers=%d distinct_instances=%d"
          % (chains, len(outers_seen), len(inst_list)), flush=True)
    return tens980, inst_list


SEPHIGH = [SEPMASK[v] & (ALL49 & ~((1 << (v + 1)) - 1)) for v in range(49)]


def enum_codes(V, k):
    out = []
    pop = popcnt
    seph = SEPHIGH

    def rec(cand, chosen, need):
        if need == 0:
            out.append(chosen)
            return
        while cand:
            if pop(cand) < need:
                return
            l = cand & -cand
            v = l.bit_length() - 1
            rec(cand & seph[v], chosen | l, need - 1)
            cand ^= l

    rec(V, 0, k)
    return out


def emit_witness(chain, E, F, G):
    A, B, C, D = chain
    slices = [A, B, C, D, E, F, G]
    assert sum(popcnt(s) for s in slices) == 34
    assert [popcnt(s) for s in slices] == [popcnt(A), popcnt(B),
                                           popcnt(C), popcnt(D),
                                           popcnt(E), popcnt(F),
                                           popcnt(G)]
    words3 = []
    for x, S in enumerate(slices):
        for w in bits(S):
            a, b = divmod(w, 7)
            words3.append((x, a, b))
    assert len(words3) == 34 and len(set(words3)) == 34
    for i in range(34):
        xi, yi, zi = words3[i]
        for j in range(i + 1, 34):
            xj, yj, zj = words3[j]
            assert ((xi - xj) % 7 in (2, 3, 4, 5) or
                    (yi - yj) % 7 in (2, 3, 4, 5) or
                    (zi - zj) % 7 in (2, 3, 4, 5)), (words3[i], words3[j])
    print("WITNESS34 slices_sizes=%s" % ([popcnt(s) for s in slices],),
          flush=True)
    for x, S in enumerate(slices):
        print(" slice%d=%s" % (x, " ".join("".join(str(d) for d in (x,) + WORDS2[w])
                                             for w in bits(S))), flush=True)
    print(" words34=" + " ".join("".join(str(d) for d in w)
                                 for w in sorted(words3)), flush=True)
    print("VERDICT FEASIBLE literal 34-code verified pairwise", flush=True)
    return True


def build_index(tens980, sz):
    idx = {}
    for T in tens980:
        vals = [1 << i for i in bits(T)]
        for comb in combinations(vals, sz):
            E = sum(comb)
            F = T ^ E
            lst = idx.get(E)
            if lst is None:
                idx[E] = [F]
            else:
                lst.append(F)
    return idx


def main():
    rows6 = hits6 = checks6 = 0
    rows5 = hits5 = checks5 = 0
    total_inst = 0
    verify_profiles_and_combos()
    tens980, inst_list = enumerate_tens_and_instances()
    total_inst = len(inst_list)

    # ---------- Phase F6: triple (4,6,4) for every instance p ----------
    # E-F and F-G are both tight; F size 6, E and G size 4.
    # p<=5: enumerate E (size 4) in AQ, look up F6, check G4 in AP.
    # p==6: enumerate G (size 4) in AP, look up F6, check E4 in AQ.
    idx4 = build_index(tens980, 4)
    enum4 = {}
    af_cache = {}
    print("PHASE6 index4_keys=%d index4_pairs=%d"
          % (len(idx4), sum(len(v) for v in idx4.values())), flush=True)
    for idx in range(total_inst):
        AP, AQ, p, q, ch = inst_list[idx]
        if p <= 5:
            El = enum4.get(AQ)
            if El is None:
                El = enum_codes(AQ, 4)
                enum4[AQ] = El
            for E in El:
                rows6 += 1
                Fs = idx4.get(E)
                if Fs is None:
                    continue
                hits6 += 1
                for F in Fs:
                    AF = af_cache.get(F)
                    if AF is None:
                        AF = allowed_of(F)
                        af_cache[F] = AF
                    V = AP & AF
                    if has_at_least4(V):
                        checks6 += 1
                        if has4(V):
                            G = find4(V)
                            assert G is not None and popcnt(G) == 4
                            emit_witness(ch, E, F, G)
                            return 1
        else:
            Gl = enum4.get(AP)
            if Gl is None:
                Gl = enum_codes(AP, 4)
                enum4[AP] = Gl
            for G in Gl:
                rows6 += 1
                Fs = idx4.get(G)
                if Fs is None:
                    continue
                hits6 += 1
                for F in Fs:
                    AF = af_cache.get(F)
                    if AF is None:
                        AF = allowed_of(F)
                        af_cache[F] = AF
                    V = AQ & AF
                    if has_at_least4(V):
                        checks6 += 1
                        if has4(V):
                            E = find4(V)
                            assert E is not None and popcnt(E) == 4
                            emit_witness(ch, E, F, G)
                            return 1
    print("PHASE6_DONE instances=%d rows=%d index_hits=%d checks=%d "
          "enum4_sets=%d"
          % (total_inst, rows6, hits6, checks6, len(enum4)), flush=True)
    del idx4, enum4, af_cache

    # ---------- Phase F5: size-5 tight side, F size 5 ----------
    # p=4: G5 in AP -> F5 -> check E4 in AQ.
    # p=5: (5,5,4) E5 in AQ -> F5 -> check G4 in AP;
    #      (4,5,5) G5 in AP -> F5 -> check E4 in AQ.
    # p=6: E5 in AQ -> F5 -> check G4 in AP.
    idx5 = build_index(tens980, 5)
    enum5 = {}
    af_cache = {}
    print("PHASE5 index5_keys=%d index5_pairs=%d"
          % (len(idx5), sum(len(v) for v in idx5.values())), flush=True)
    for idx in range(total_inst):
        AP, AQ, p, q, ch = inst_list[idx]
        if p == 4:
            dirs = (("G5->F5,checkE4", AP, AQ),)
        elif p == 5:
            dirs = (("E5->F5,checkG4", AQ, AP),
                    ("G5->F5,checkE4", AP, AQ))
        else:
            dirs = (("E5->F5,checkG4", AQ, AP),)
        for tag, side_mask, check_mask in dirs:
            side_codes = enum5.get(side_mask)
            if side_codes is None:
                side_codes = enum_codes(side_mask, 5)
                enum5[side_mask] = side_codes
            for M in side_codes:
                rows5 += 1
                Fs = idx5.get(M)
                if Fs is None:
                    continue
                hits5 += 1
                for F in Fs:
                    AF = af_cache.get(F)
                    if AF is None:
                        AF = allowed_of(F)
                        af_cache[F] = AF
                    V = check_mask & AF
                    if has_at_least4(V):
                        checks5 += 1
                        if has4(V):
                            O = find4(V)
                            assert O is not None and popcnt(O) == 4
                            if tag.startswith("E"):
                                E, G = M, O
                            else:
                                E, G = O, M
                            emit_witness(ch, E, F, G)
                            return 1
    print("PHASE5_DONE instances=%d rows=%d index_hits=%d checks=%d "
          "enum5_sets=%d"
          % (total_inst, rows5, hits5, checks5, len(enum5)), flush=True)
    total_rows = rows6 + rows5
    total_hits = hits6 + hits5
    total_checks = checks6 + checks5
    print("ALL_PHASES_DONE instances=%d combos=7 rows=%d "
          "index_hits=%d has4_calls=%d"
          % (total_inst, total_rows, total_hits, total_checks), flush=True)
    print("VERDICT INFEASIBLE no 34-word three-letter code "
          "(independent canonical-combo tight-index certificate)", flush=True)
    return 0
if __name__ == "__main__":
    sys.exit(main())
