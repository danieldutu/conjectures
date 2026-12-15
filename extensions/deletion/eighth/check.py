#!/usr/bin/env python3
"""Portable verification of the eighth-cutoff deletion-code bounds.

Two finite ingredients are checked directly from definitions:

1. For sums m = 15, ..., 23 (lengths n = m - 8), the ten-prefix relaxation
   with skip budget 7 has no admissible selection, while an explicit
   pairwise-disjoint selection with exactly 8 skips exists at every length.
   A normalized construction of size q(m) - 14 is also checked literally
   (disjoint one-deletion output sets), where q(m) counts partitions of m
   into distinct positive parts.

2. For larger sums, a 606-state dominance invariant supplies an inductive
   covering certificate.  The checker verifies from literal bitstring
   deletions that every projected entry state at m = 24 is covered, every
   interior-step successor of every certificate state is covered, and both
   terminal exit scans (parities m = 24 and m = 25) have no survivor.

Standard library only.  Run from any directory with python3 -B check.py.
The sibling file invariant.json is authenticated by its explicit SHA-256.
"""
import hashlib
import itertools
import json
import os
import sys
from functools import lru_cache

if not __debug__:
    raise SystemExit("refusing to run under -O: assertions are required")

EXPECTED_INVARIANT_SHA256 = (
    "9277f2fc0832c7863868a3b55a40fdd745ff97973988d176f5e5179a9655e44e"
)
BUDGET = 7
M_LIST = list(range(15, 24))
PREFIXES = [(), (1,), (2,), (1, 2), (3,), (1, 3), (4,), (1, 4), (2, 3), (5,)]
PREFIX_SET = set(PREFIXES)
CACHE_CAP = 200000


class VerificationError(Exception):
    pass


def require(condition, message):
    if not condition:
        raise VerificationError(message)


if hasattr(int, "bit_count"):
    def popcount(x):
        return x.bit_count()
else:
    def popcount(x):
        return bin(x).count("1")


# =====================================================================
# Part 1: finite range m = 15..23
# =====================================================================

_ball_cache = {}


def deletion_supports(s, L):
    """Distinct supports of all one-bit deletions of a length-L word s."""
    key = (s, L)
    got = _ball_cache.get(key)
    if got is not None:
        return got
    out = set()
    for p in range(1, L + 1):
        t = tuple(q - 1 if q > p else q for q in s if q != p)
        out.add(t)
    res = frozenset(out)
    _ball_cache[key] = res
    return res


def extension_label(w, m):
    """Unique length-m support of sum m extending length-(m-1) support w."""
    cands = set()
    for p in range(1, m + 1):
        left = tuple(r for r in w if r < p)
        right = tuple(r + 1 for r in w if r >= p)
        base = left + right
        sb = sum(base)
        if sb == m:
            cands.add(base)
        if sb + p == m:
            cands.add(left + (p,) + right)
    require(len(cands) == 1,
            "extension uniqueness failed w=%r m=%d got=%r" % (w, m, cands))
    return next(iter(cands))


def enumerate_labels(m):
    labels = []
    for P in PREFIXES:
        s = sum(P)
        rmin = 7 if not P else P[-1] + 1
        rmax = (m - s - 1) // 2
        for r in range(rmin, rmax + 1):
            j = m - r - s
            if j > r:
                labels.append(tuple(P) + (r, j))
    return sorted(set(labels))


def build_raw_options(m, labels):
    """Forward construction from admissible words of weights 2..4."""
    n = m - 8
    labelset = set(labels)
    raw = {g: set() for g in labels}
    mapped = 0
    for k in (2, 3, 4):
        for w in itertools.combinations(range(1, n + 1), k):
            if sum(w) > m:
                continue
            g = extension_label(w, m)
            if g in labelset:
                raw[g].add(w)
                mapped += 1
    direct_total = 0
    for g in labels:
        direct = set()
        for w in deletion_supports(g, m):
            if len(w) >= 2 and w[-1] <= n:
                direct.add(w)
        require(direct == raw[g],
                "forward/direct options mismatch m=%d g=%r fwd=%r direct=%r"
                % (m, g, sorted(raw[g]), sorted(direct)))
        direct_total += len(direct)
    require(mapped == direct_total,
            "mapped count mismatch m=%d %d %d" % (m, mapped, direct_total))
    return raw, mapped


@lru_cache(maxsize=None)
def parts_distinct_from(total, start):
    if total == 0:
        return ((),)
    res = []
    for p in range(start, total + 1):
        rem = total - p
        if rem == 0:
            res.append((p,))
        elif rem > p:
            for rest in parts_distinct_from(rem, p + 1):
                res.append((p,) + rest)
    return tuple(res)


def all_distinct_parts(m):
    return list(parts_distinct_from(m, 1))


def q_distinct(m):
    dp = [0] * (m + 1)
    dp[0] = 1
    for p in range(1, m + 1):
        for s in range(m, p - 1, -1):
            dp[s] += dp[s - p]
    return dp[m]


def verify_construction_and_control(m, n, labels, raw, q):
    """Verify the q(m)-14 construction and the explicit 8-skip control."""
    allparts = all_distinct_parts(m)
    require(len(allparts) == q,
            "partition count mismatch m=%d %d %d" % (m, len(allparts), q))
    require(len(set(allparts)) == q, "duplicate partitions m=%d" % m)
    low_four = [(1, 6), (2, 5), (3, 4), (1, 2, 4)]
    top = [g for g in allparts if g[-1] <= n]
    require(len(top) == q - 19,
            "top layer size m=%d got %d expected %d"
            % (m, len(top), q - 19))
    full_words = [()] + top + low_four
    require(len(full_words) == q - 14,
            "construction size mismatch m=%d" % m)
    require(len(set(full_words)) == len(full_words),
            "construction duplicates m=%d" % m)
    used = set()
    for x in full_words:
        b = deletion_supports(x, n)
        require(used.isdisjoint(b),
                "construction collision m=%d x=%r y=%r"
                % (m, x, sorted(used & b)[:3]))
        used.update(b)
    chosen = {}
    skipped = []
    for g in labels:
        P, r, j = g[:-2], g[-2], g[-1]
        if j <= n:
            w = g
        elif (P, r) in (((1,), 6), ((2,), 5), ((3,), 4), ((1, 2), 4)) \
                and j == n + 1:
            w = tuple(P) + (r,)
        else:
            skipped.append(g)
            continue
        require(w in raw[g],
                "control w not option m=%d g=%r w=%r" % (m, g, w))
        chosen[g] = w
    require(len(skipped) == 8,
            "control skip count m=%d got %d expected 8"
            % (m, len(skipped)))
    require(len(chosen) == len(labels) - 8,
            "control take count m=%d" % m)
    used2 = set()
    for g, w in chosen.items():
        b = deletion_supports(w, n)
        require(used2.isdisjoint(b),
                "control collision m=%d g=%r w=%r" % (m, g, w))
        used2.update(b)
    ten_available = sum(1 for g in labels if g[-1] <= n)
    ten_oversized = len(labels) - ten_available
    require(len(skipped) + 4 == ten_oversized,
            "control skipped+4 != oversized m=%d" % m)
    return {
        "q": q,
        "labels": len(labels),
        "top": ten_available,
        "top_layer": len(top),
        "oversized": ten_oversized,
        "skipped": [g for g in skipped],
        "takes": len(chosen),
    }


def build_csp(labels, option_words, n):
    """Build option dominance-pruned conflict CSP for labels."""
    raw_balls = {}
    for ws in option_words:
        for w in ws:
            if w not in raw_balls:
                raw_balls[w] = deletion_supports(w, n)
    out_id = {}
    for ws in option_words:
        for w in ws:
            for y in raw_balls[w]:
                if y not in out_id:
                    out_id[y] = len(out_id)
    kept_per_label = []
    raw_count = 0
    kept_count = 0
    dominated_count = 0
    dup_count = 0
    for ws in option_words:
        raw_count += len(ws)
        arr = []
        for w in sorted(ws):
            bset = raw_balls[w]
            bmask = 0
            for y in bset:
                bmask |= 1 << out_id[y]
            arr.append((w, bmask, bset))
        ded = []
        seen = set()
        for item in arr:
            if item[1] in seen:
                dup_count += 1
                continue
            seen.add(item[1])
            ded.append(item)
        kept = []
        for i, a in enumerate(ded):
            dom = False
            for j, b in enumerate(ded):
                if i == j:
                    continue
                if b[1] != a[1] and (b[1] & a[1]) == b[1]:
                    dom = True
                    break
            if dom:
                dominated_count += 1
            else:
                kept.append(a)
        kept_count += len(kept)
        kept_per_label.append(kept)
    opt_w = []
    opt_ball = []
    opt_bset = []
    opt_label = []
    label_opt_mask = []
    label_opt_ids = []
    bucket = [0] * len(out_id)
    for gi, kept in enumerate(kept_per_label):
        mask = 0
        ids = []
        for w, bmask, bset in kept:
            oid = len(opt_w)
            opt_w.append(w)
            opt_ball.append(bmask)
            opt_bset.append(bset)
            opt_label.append(gi)
            mask |= 1 << oid
            ids.append(oid)
            for y in bset:
                bucket[out_id[y]] |= 1 << oid
        label_opt_mask.append(mask)
        label_opt_ids.append(ids)
    O = len(opt_w)
    opt_conf = [0] * O
    for bmask in bucket:
        x = bmask
        while x:
            lsb = x & -x
            i = lsb.bit_length() - 1
            opt_conf[i] |= bmask
            x ^= lsb
    opt_degree = [popcount(c) for c in opt_conf]
    order_per_label = []
    for ids in label_opt_ids:
        order_per_label.append(
            sorted(ids, key=lambda i: (opt_degree[i], opt_w[i]))
        )
    for i in range(O):
        require((opt_conf[i] >> i) & 1,
                "conflict self bit missing i=%d" % i)
        require(opt_ball[i] != 0, "empty ball")
    return {
        "labels": labels,
        "opt_w": opt_w,
        "opt_ball": opt_ball,
        "opt_bset": opt_bset,
        "opt_label": opt_label,
        "label_opt_mask": label_opt_mask,
        "label_opt_ids": label_opt_ids,
        "order_per_label": order_per_label,
        "opt_conf": opt_conf,
        "opt_degree": opt_degree,
        "O": O,
        "nout": len(out_id),
        "raw_count": raw_count,
        "kept_count": kept_count,
        "dup_count": dup_count,
        "dominated_count": dominated_count,
    }


def run_search(csp, budget, initial_forbidden=0):
    labels = csp["labels"]
    L = len(labels)
    label_masks = csp["label_opt_mask"]
    opt_conf = csp["opt_conf"]
    order_per_label = csp["order_per_label"]
    failed = {}
    nodes = [0]
    full_rem = (1 << L) - 1

    def dfs(remaining, forbidden, b):
        nodes[0] += 1
        forced = []
        while True:
            zeros = []
            best_g = -1
            best_cnt = 10 ** 9
            rem = remaining
            while rem:
                lsb = rem & -rem
                g = lsb.bit_length() - 1
                rem ^= lsb
                avail = label_masks[g] & ~forbidden
                if avail == 0:
                    zeros.append(g)
                else:
                    cnt = popcount(avail)
                    if cnt < best_cnt:
                        best_cnt = cnt
                        best_g = g
            if not zeros:
                break
            if len(zeros) > b:
                return None
            for g in zeros:
                remaining &= ~(1 << g)
                forbidden &= ~label_masks[g]
                forced.append(g)
            b -= len(zeros)
            if remaining == 0:
                return [(g, None) for g in forced]
        if remaining == 0:
            return [(g, None) for g in forced]
        key = (remaining, forbidden)
        prev = failed.get(key, -1)
        if b <= prev:
            return None
        g = best_g
        avail = label_masks[g] & ~forbidden
        new_rem = remaining & ~(1 << g)
        for oi in order_per_label[g]:
            if not ((avail >> oi) & 1):
                continue
            new_forb = (forbidden | opt_conf[oi]) & ~label_masks[g]
            sub = dfs(new_rem, new_forb, b)
            if sub is not None:
                pref = [(fg, None) for fg in forced]
                pref.append((g, oi))
                pref.extend(sub)
                return pref
        if b > 0:
            new_forb = forbidden & ~label_masks[g]
            sub = dfs(new_rem, new_forb, b - 1)
            if sub is not None:
                pref = [(fg, None) for fg in forced]
                pref.append((g, None))
                pref.extend(sub)
                return pref
        if b > prev:
            failed[key] = b
            if len(failed) > CACHE_CAP:
                failed.clear()
        return None

    if L == 0:
        return [], {"nodes": 0, "cache": 0}
    result = dfs(full_rem, initial_forbidden, budget)
    return result, {"nodes": nodes[0], "cache": len(failed)}


def replay_selection(csp, assign, n, label_words_raw):
    """Verify a solver assignment literally; return (skips, chosen dict)."""
    labels = csp["labels"]
    opt_w = csp["opt_w"]
    require(assign is not None, "no assignment to replay")
    seen_labels = set()
    chosen = {}
    skips = 0
    for gi, oi in assign:
        require(gi not in seen_labels,
                "duplicate label in assignment %r" % (labels[gi],))
        seen_labels.add(gi)
        g = labels[gi]
        if oi is None:
            skips += 1
            continue
        w = opt_w[oi]
        require(w in label_words_raw[gi],
                "chosen w not eligible option g=%r w=%r" % (g, w))
        chosen[g] = w
    require(len(seen_labels) == len(labels),
            "assignment missing labels: got %d of %d"
            % (len(seen_labels), len(labels)))
    used = set()
    for g, w in chosen.items():
        b = deletion_supports(w, n)
        require(used.isdisjoint(b),
                "replay collision g=%r w=%r hit=%r"
                % (g, w, sorted(used & b)[:3]))
        used.update(b)
    return skips, chosen


def check_finite_range():
    print("PART 1: finite range m=15..23, ten-prefix relaxation, budget 7")
    controls = {}
    for m in M_LIST:
        n = m - 8
        labels = enumerate_labels(m)
        raw, mapped = build_raw_options(m, labels)
        q = q_distinct(m)
        ctrl = verify_construction_and_control(m, n, labels, raw, q)
        controls[m] = ctrl
        print(
            "  control m=%d n=%d q=%d q-14=%d q-13=%d labels=%d "
            "available_top=%d top_layer=%d oversized=%d unscanned=%d "
            "raw_options=%d control_takes=%d control_skips=%d "
            "construction_size=%d" %
            (m, n, q, q - 14, q - 13, ctrl["labels"], ctrl["top"],
             ctrl["top_layer"], ctrl["oversized"],
             (q - 7) - ctrl["labels"], mapped,
             ctrl["takes"], len(ctrl["skipped"]), q - 14)
        )
    print("  exact relaxation search in increasing m")
    for m in M_LIST:
        n = m - 8
        labels = enumerate_labels(m)
        raw, mapped = build_raw_options(m, labels)
        order = sorted(range(len(labels)),
                       key=lambda i: (len(raw[labels[i]]), labels[i]))
        labels_s = [labels[i] for i in order]
        opt_words = [sorted(raw[g]) for g in labels_s]
        csp = build_csp(labels_s, opt_words, n)
        assign, stats = run_search(csp, BUDGET, 0)
        if assign is not None:
            skips, chosen = replay_selection(csp, assign, n, opt_words)
            raise VerificationError(
                "unexpected survivor at m=%d with %d skips"
                % (m, skips)
            )
        print(
            "  rejected m=%d no literal selection with <=%d skips "
            "(control 8); labels=%d raw_options=%d kept_options=%d "
            "dups=%d dominated=%d outputs=%d nodes=%d cache=%d" %
            (m, BUDGET, len(labels), csp["raw_count"],
             csp["kept_count"], csp["dup_count"],
             csp["dominated_count"], csp["nout"],
             stats["nodes"], stats["cache"])
        )
    print("PART 1 OK: all nine lengths m=15..23 have exact minimum "
          "8 skips; q(m)-14 constructions verified")
    return controls


# =====================================================================
# Part 2: 606-state invariant for m >= 24
# =====================================================================

def bits_from_tuple(t):
    w = 0
    for p in t:
        w |= 1 << (p - 1)
    return w


def tuple_from_bits(w):
    out = []
    i = 0
    while w:
        if w & 1:
            out.append(i + 1)
        w >>= 1
        i += 1
    return tuple(out)


def del_bits(w, L):
    """All supports from deleting one bit of a length-L word (int bitmask)."""
    out = set()
    for k in range(L):
        low = w & ((1 << k) - 1)
        high = w >> (k + 1)
        out.add(low | (high << k))
    return out


def label_options(g_bits, m, n):
    """Distinct balls D_n(w) for eligible w in D_m(g)."""
    balls = []
    seen = set()
    for w in del_bits(g_bits, m):
        if popcount(w) >= 2 and w.bit_length() <= n:
            ball = frozenset(del_bits(w, n))
            if ball not in seen:
                seen.add(ball)
                balls.append(ball)
    return balls


def column_groups_raw(m, n, r):
    """Literal groups in column r: (P, r, j, list of ball word-sets)."""
    groups = []
    for P in PREFIXES:
        s = sum(P)
        if P:
            if not (r > P[-1]):
                continue
        else:
            if not (r >= 7):
                continue
        j = m - r - s
        if not (r < j):
            continue
        g = tuple(P) + (r, j)
        g_bits = bits_from_tuple(g)
        balls = label_options(g_bits, m, n)
        groups.append((P, r, j, balls))
    return groups


def make_columns(m, n, rlist, extra_words=()):
    """Build literal columns interned over a word universe."""
    raw_all = []
    words_set = set(extra_words)
    for r in rlist:
        groups = column_groups_raw(m, n, r)
        raw_all.append((r, groups))
        for (_, _, _, balls) in groups:
            for ball in balls:
                words_set.update(ball)
    words = sorted(words_set)
    ids = {w: i for i, w in enumerate(words)}
    cols = []
    for (r, groups) in raw_all:
        mask_groups = []
        for (P, rr, j, balls) in groups:
            masks = set()
            for ball in balls:
                bm = 0
                for w in ball:
                    bm |= 1 << ids[w]
                masks.add(bm)
            mask_groups.append((P, rr, j, tuple(sorted(masks))))
        cols.append((r, groups, mask_groups))
    return cols, words, ids


def retention_mask(words, m, r):
    lo = r - 1
    hi = m - r - 1
    ret = 0
    for idx, w in enumerate(words):
        tup = tuple_from_bits(w)
        ok = True
        for p in tup:
            if not (p <= 5 or lo <= p <= hi):
                ok = False
                break
        if ok:
            ret |= 1 << idx
    return ret


def project_mask(U, bmap):
    res = 0
    x = U
    while x:
        lsb = x & -x
        idx = lsb.bit_length() - 1
        res |= bmap[idx]
        x ^= lsb
    return res


def advance_groups(states, mask_groups):
    for gi, (_P, _r, _j, opts) in enumerate(mask_groups):
        new = set()
        add = new.add
        for key in states:
            e = key & 7
            U = key >> 3
            if e < 7:
                add(key + 1)
            for bm in opts:
                if not (U & bm):
                    add(((U | bm) << 3) | e)
        states = new
        if not states:
            break
    return states


def filter_states(states, ret):
    new = set()
    add = new.add
    for key in states:
        add((((key >> 3) & ret) << 3) | (key & 7))
    return new


def decode_tag_list(outputs, i, m):
    res = []
    for tag in outputs:
        parts = []
        for tok in tag:
            if 1 <= tok <= 5:
                parts.append(tok)
            elif tok == 10:
                parts.append(i)
            elif tok == 9:
                parts.append(i - 1)
            elif 13 <= tok <= 18:
                b = 20 - tok
                parts.append(m - i - b)
            else:
                raise VerificationError("bad tag token %r" % (tok,))
        t = tuple(parts)
        if any(t[k] >= t[k + 1] for k in range(len(t) - 1)):
            raise VerificationError(
                "non-increasing tag expansion %r at i=%d m=%d"
                % (tag, i, m)
            )
        res.append(t)
    return res


def expected_tag_lists():
    out = []
    for Q in PREFIXES:
        if Q:
            out.append(list(Q))
    for Q in PREFIXES:
        out.append(list(Q) + [10])
    for Q in PREFIXES:
        p = sum(Q)
        for b in range(p + 2, 8):
            out.append(list(Q) + [20 - b])
    for Q in PREFIXES:
        p = sum(Q)
        for b in range(p + 3, 8):
            out.append(list(Q) + [9, 20 - b])
    return out


def expected_boundary_tuples(i, m):
    out = []
    for Q in PREFIXES:
        if Q:
            out.append(tuple(Q))
    for Q in PREFIXES:
        out.append(tuple(Q) + (i,))
    for Q in PREFIXES:
        p = sum(Q)
        for b in range(p + 2, 8):
            out.append(tuple(Q) + (m - i - b,))
    for Q in PREFIXES:
        p = sum(Q)
        for b in range(p + 3, 8):
            out.append(tuple(Q) + (i - 1, m - i - b))
    return out


class OrderedCover(object):
    """States (e, mask) with fewer skips and subset mask dominate harder ones."""

    def __init__(self, states):
        self.items = sorted(
            states, key=lambda em: (em[0], popcount(em[1]), em[1])
        )
        self.cache = {}

    def covers(self, e, mask):
        key = (e, mask)
        got = self.cache.get(key)
        if got is not None:
            return got
        ok = False
        for le, lm in self.items:
            if le > e:
                break
            if (lm & mask) == lm:
                ok = True
                break
        self.cache[key] = ok
        return ok


class StepEngine(object):
    """One interior column T at m=26, i=9, incoming cut 8."""

    def __init__(self, outputs, m=26, i=9, n=18):
        self.m = m
        self.i = i
        self.n = n
        in_i = i - 1
        in_tuples = decode_tag_list(outputs, in_i, m)
        out_tuples = decode_tag_list(outputs, i, m)
        require(in_tuples == expected_boundary_tuples(in_i, m),
                "incoming boundary tuple mismatch")
        require(out_tuples == expected_boundary_tuples(i, m),
                "outgoing boundary tuple mismatch")
        in_words = [bits_from_tuple(t) for t in in_tuples]
        out_to_bit = {}
        for b, t in enumerate(out_tuples):
            w = bits_from_tuple(t)
            require(w not in out_to_bit, "duplicate expanded boundary output")
            out_to_bit[w] = 1 << b
        self.cols, self.words, self.ids = make_columns(
            m, n, [i], extra_words=in_words
        )
        (_r, raw_groups, mask_groups) = self.cols[0]
        self.in_idbit = [1 << self.ids[w] for w in in_words]
        self.out_bmap = [out_to_bit.get(w, 0) for w in self.words]
        self.opt_counts = [len(g[3]) for g in mask_groups]
        self.mask_groups = mask_groups
        self.retain = retention_mask(self.words, m, i)
        self.group_labels = [(P, r, j) for (P, r, j, _) in raw_groups]

    def unpack(self, mask):
        U0 = 0
        x = mask
        while x:
            lsb = x & -x
            b = lsb.bit_length() - 1
            U0 |= self.in_idbit[b]
            x ^= lsb
        return U0

    def successors(self, mask, e0):
        U0 = self.unpack(mask)
        states = {(U0 << 3) | e0}
        states = advance_groups(states, self.mask_groups)
        results = set()
        if states:
            bmap = self.out_bmap
            ret = self.retain
            for key in states:
                e = key & 7
                U = (key >> 3) & ret
                results.add((e, project_mask(U, bmap)))
        return results


class ExitEngine(object):
    """Literal terminal columns from cut I=8 at representative (m, delta)."""

    def __init__(self, outputs, m, delta):
        self.m = m
        self.I = 8
        self.delta = delta
        self.n = m - 8
        I = self.I
        in_tuples = decode_tag_list(outputs, I, m)
        require(in_tuples == expected_boundary_tuples(I, m),
                "exit boundary tuple mismatch")
        in_words = [bits_from_tuple(t) for t in in_tuples]
        lastr = (m - 1) // 2
        rlist = list(range(I + 1, lastr + 1))
        self.cols, self.words, self.ids = make_columns(
            m, self.n, rlist, extra_words=in_words
        )
        self.in_idbit = [1 << self.ids[w] for w in in_words]
        self.mask_cols = []
        self.col_counts = []
        for (r, raw_groups, mask_groups) in self.cols:
            ret = retention_mask(self.words, m, r)
            self.mask_cols.append((r, mask_groups, ret))
            self.col_counts.append(len(mask_groups))
        self.opt_masks = [
            [len(g[3]) for g in mask_groups]
            for (_r, mask_groups, _ret) in self.mask_cols
        ]

    def unpack(self, mask):
        U0 = 0
        x = mask
        while x:
            lsb = x & -x
            b = lsb.bit_length() - 1
            U0 |= self.in_idbit[b]
            x ^= lsb
        return U0

    def survives(self, mask, e0):
        U0 = self.unpack(mask)
        states = {(U0 << 3) | e0}
        for (r, mask_groups, ret) in self.mask_cols:
            for gi, (_P, _r, _j, opts) in enumerate(mask_groups):
                new = set()
                add = new.add
                for key in states:
                    e = key & 7
                    U = key >> 3
                    if e < 7:
                        add(key + 1)
                    for bm in opts:
                        if not (U & bm):
                            add(((U | bm) << 3) | e)
                states = new
                if not states:
                    return False
            states = filter_states(states, ret)
        return bool(states)


def load_invariant():
    path = os.path.join(
        os.path.dirname(os.path.abspath(__file__)), "invariant.json"
    )
    with open(path, "rb") as f:
        raw = f.read()
    digest = hashlib.sha256(raw).hexdigest()
    require(digest == EXPECTED_INVARIANT_SHA256,
            "invariant.json sha256 mismatch: got %s expected %s"
            % (digest, EXPECTED_INVARIANT_SHA256))
    print("INPUT invariant.json sha256=%s (pinned digest matches)" % digest)
    inv = json.loads(raw.decode("utf-8"))
    require(isinstance(inv, dict) and "outputs" in inv and "states" in inv,
            "invariant.json missing required keys")
    return inv


def check_certificate(inv):
    print("PART 2: 606-state covering invariant for m>=24")
    outputs = inv["outputs"]
    states_raw = inv["states"]
    require(outputs == expected_tag_lists(),
            "outputs tag list does not match 65-row specification")
    require(len(outputs) == 65, "outputs length %d" % len(outputs))
    cert = []
    seen = set()
    for item in states_raw:
        require(isinstance(item, list) and len(item) == 2,
                "bad state %r" % (item,))
        e, mask = item
        require(type(e) is int and type(mask) is int,
                "non-int state %r" % (item,))
        require(0 <= e <= 7, "skip count out of range %r" % (item,))
        require(0 <= mask < (1 << 65), "mask out of 65 bits %r" % (item,))
        require((e, mask) not in seen, "duplicate state %r" % (item,))
        seen.add((e, mask))
        cert.append((e, mask))
    require(len(cert) == 606, "expected 606 states, got %d" % len(cert))
    print("  outputs=65 tag-list-ok states=%d format-ok" % len(cert))

    m = 24
    n = 16
    rlist = list(range(2, 9))
    cols, words, ids = make_columns(m, n, rlist)
    raw_group_count = sum(
        len(raw_groups) for (_r, raw_groups, _mg) in cols
    )
    print("  entry m=24 n=16 groups=%d output_words=%d"
          % (raw_group_count, len(words)))
    entry_cut = decode_tag_list(outputs, 8, m)
    require(entry_cut == expected_boundary_tuples(8, m),
            "entry boundary tuple mismatch")
    word_to_bit = {}
    for b, t in enumerate(entry_cut):
        w = bits_from_tuple(t)
        require(w not in word_to_bit, "duplicate entry boundary output")
        word_to_bit[w] = 1 << b
    entry_bmap = [word_to_bit.get(w, 0) for w in words]

    states = {0}
    for (r, raw_groups, mask_groups) in cols:
        states = advance_groups(states, mask_groups)
        ret = retention_mask(words, m, r)
        states = filter_states(states, ret)
        print("  entry column r=%d states=%d" % (r, len(states)))
    proj_min_e = {}
    for key in states:
        e = key & 7
        U = key >> 3
        mask = project_mask(U, entry_bmap)
        old = proj_min_e.get(mask)
        if old is None or e < old:
            proj_min_e[mask] = e
    ehist = {}
    for e in proj_min_e.values():
        ehist[e] = ehist.get(e, 0) + 1
    require(len(proj_min_e) == 5756,
            "expected 5756 projected entry masks, got %d"
            % len(proj_min_e))
    print("  entry projected distinct=%d ehist=%r"
          % (len(proj_min_e), sorted(ehist.items())))

    cover = OrderedCover(cert)
    entry_missed = []
    for mask, e in proj_min_e.items():
        if not cover.covers(e, mask):
            entry_missed.append((e, mask))
    require(not entry_missed,
            "first uncovered entry e=%d mask=%d" % entry_missed[0]
            if entry_missed else "entry coverage failure")
    print("  entry coverage missed=0/%d" % len(proj_min_e))

    step = StepEngine(outputs, m=26, i=9, n=18)
    print("  step m=26 i=9 groups=%d choices=%r words=%d"
          % (len(step.group_labels), step.opt_counts, len(step.words)))
    succ_total = 0
    succ_missed = []
    for (e, mask) in cert:
        succs = step.successors(mask, e)
        succ_total += len(succs)
        for e2, m2 in succs:
            if not cover.covers(e2, m2):
                succ_missed.append(((e, mask), (e2, m2)))
    require(succ_total == 5390,
            "expected 5390 successor pairs, got %d" % succ_total)
    require(not succ_missed,
            "first uncovered successor %r" % (succ_missed[0],)
            if succ_missed else "successor coverage failure")
    print("  step successors total=%d missed=0" % succ_total)

    exit8 = ExitEngine(outputs, m=24, delta=8)
    exit9 = ExitEngine(outputs, m=25, delta=9)
    print("  exits delta8 cols=%r delta9 cols=%r"
          % (exit8.col_counts, exit9.col_counts))
    exit8_survivors = []
    exit9_survivors = []
    for (e, mask) in cert:
        if exit8.survives(mask, e):
            exit8_survivors.append((e, mask))
        if exit9.survives(mask, e):
            exit9_survivors.append((e, mask))
    require(not exit8_survivors,
            "exit8 survivor %r" % (exit8_survivors[0],)
            if exit8_survivors else "exit8 failure")
    require(not exit9_survivors,
            "exit9 survivor %r" % (exit9_survivors[0],)
            if exit9_survivors else "exit9 failure")
    print("  exits checked=%d delta8_survivors=0 delta9_survivors=0"
          % len(cert))
    print("PART 2 OK: entry coverage, step closure and both empty exits "
          "verified")
    return {
        "states": len(cert),
        "entry_masks": len(proj_min_e),
        "successors": succ_total,
    }


def main():
    try:
        check_finite_range()
        inv = load_invariant()
        summary = check_certificate(inv)
    except VerificationError as exc:
        print("VERDICT: FAILED (%s)" % exc)
        return 1
    print(
        "INDUCTION REPLAY: entry frontier covered; every successor of "
        "every certificate state covered; both parity exits empty"
    )
    print(
        "VERDICT: VERIFIED states=%d entry_masks=%d successors=%d "
        "finite_m=15..23_min_skips=8 construction_size=q(m)-14"
        % (summary["states"], summary["entry_masks"],
           summary["successors"])
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
