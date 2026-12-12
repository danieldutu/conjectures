"""Definitions for binary single-deletion codes with position sum at most n+4.

Positions are numbered 1..n.  A word is a string of length n over
{"0", "1"}; position i holds x_i.  The position sum is
s(x) = sum(i for i where x_i == "1").  D(x) is the set of length-(n-1)
strings obtained by deleting exactly one position (duplicates removed).
"""

from __future__ import annotations


def support_of(word):
    return tuple(i + 1 for i, ch in enumerate(word) if ch == "1")


def word_of_support(n, support):
    support = frozenset(support)
    return "".join("1" if i + 1 in support else "0" for i in range(n))


def position_sum(word):
    return sum(support_of(word))


def deletions(word):
    return frozenset(word[:i] + word[i + 1:] for i in range(len(word)))


def cutoff(n):
    return n + 4


def admissible_words(n):
    """All length-n words with s(x) <= n+4, sorted by (sum, word)."""
    words = []

    def rec(pos, remaining, chosen):
        if pos > n:
            words.append(word_of_support(n, chosen))
            return
        rec(pos + 1, remaining, chosen)
        if pos <= remaining:
            chosen.append(pos)
            rec(pos + 1, remaining - pos, chosen)
            chosen.pop()

    rec(1, cutoff(n), [])
    words.sort(key=lambda w: (position_sum(w), w))
    return words


def top_layer(n):
    m = cutoff(n)
    return [w for w in admissible_words(n) if position_sum(w) == m]


def below_layer(n):
    m = cutoff(n)
    return [w for w in admissible_words(n) if position_sum(w) < m]


def distinct_partitions_q(m):
    """q(m): partitions of m into distinct positive parts (DP over parts)."""
    dp = [0] * (m + 1)
    dp[0] = 1
    for part in range(1, m + 1):
        for total in range(m, part - 1, -1):
            dp[total] += dp[total - part]
    return dp[m]


def construction_words(n):
    """Top layer plus the zero word and the word supported on {1, 2}."""
    words = top_layer(n) + ["0" * n, word_of_support(n, (1, 2))]
    words.sort(key=lambda w: (position_sum(w), w))
    return words


def is_code(words):
    seen = set()
    for word in words:
        outs = deletions(word)
        if seen & outs:
            return False
        seen |= outs
    return True


def output_index(words):
    """Map each deletion output to the list of indices of words producing it."""
    index = {}
    for i, word in enumerate(words):
        for out in deletions(word):
            index.setdefault(out, []).append(i)
    return index


def conflict_masks(words):
    """Bitmask per word: bit j set iff words i != j share a deletion output."""
    index = output_index(words)
    masks = [0] * len(words)
    for owners in index.values():
        if len(owners) < 2:
            continue
        union = 0
        for j in owners:
            union |= 1 << j
        for j in owners:
            masks[j] |= union & ~(1 << j)
    return masks


def top_neighbors(below_word, top_index_by_output):
    """Top words sharing a deletion output with a below word.

    top_index_by_output maps an output string to top-layer indices.
    Returns a bitmask over top-layer indices.
    """
    mask = 0
    for out in deletions(below_word):
        for t in top_index_by_output.get(out, ()):  # at most one by construction check elsewhere
            mask |= 1 << t
    return mask


def build_top_by_output(top_words):
    by_output = {}
    for t, word in enumerate(top_words):
        for out in deletions(word):
            by_output.setdefault(out, []).append(t)
    return by_output


def popcount(x):
    return bin(x).count("1")


def mask_indices(mask):
    out = []
    while mask:
        low = mask & -mask
        out.append(low.bit_length() - 1)
        mask ^= low
    return out
