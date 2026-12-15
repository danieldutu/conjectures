"""Exact all-odds certificate for excess-five network reliability.

This script reads the three data files next to it:

    odds-cores.json    labelled simple cubic cores, counts, witness masks, split sizes
    odds-anchors.json  39 positive tangent-plane anchors for degrees 4, 5, 6
    odds-extra.json    168 auxiliary anchors for interval branches

It recomputes with exact integer and rational arithmetic:

1. validity, three-edge connectivity, connected-deletion sets, labelled mass
   census and edge orbits of the fourteen cores;
2. the gradients, Euler identities, upward-rounded ceilings and exact
   gradient ordering of the 39 anchors;
3. the 168 auxiliary anchors and their agreement with the computed orbits;
4. the cubic ceiling and the Petersen witness counts for 30 <= m <= 69;
5. the 69 unrestricted attempts, 47 required positives, 22 prescribed
   failures, and all 204 split orbit-interval polynomials: 251 strictly
   positive final quartics in the failure odds x > 0;
6. the uniform comparison for every m >= 70 from the balanced mean, the
   common degree 4, 5, 6 ceilings, the cubic envelope and an exact Sturm
   certificate for the comparison quartic.

Conditional scope.  The certificate verifies the finite and uniform
comparison arithmetic from the bundled inputs.  It does not reprove the
weighted reduction to cubic cores, root concavity and the tangent-plane
upper bound, the cubic star envelope, or the balanced classification from
the companion verification.  It is a computer-assisted check, not external
validation.  Run with assertions enabled:

    python3 -B odds.py
"""

if not __debug__:
    raise SystemExit("Run without -O: assertions are required for exact checks")

import json
import time
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import comb, factorial, gcd, isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
FULL = (1 << 10) - 1
POP = [bin(mask).count("1") for mask in range(1 << 10)]


def fail(stage, **info):
    print("FIRST DISCREPANCY %s %r" % (stage, info), flush=True)
    raise SystemExit(1)


def load_json(name):
    with (HERE / name).open(encoding="utf-8") as handle:
        return json.load(handle)


# ------------------------------------------------------------
# Graph helpers
# ------------------------------------------------------------

def adjacency(edges):
    if len(edges) != len(set(edges)) or len(edges) != 15:
        fail("edge count", edges=edges)
    adj = [0] * 10
    for u, v in edges:
        if not (0 <= u < v < 10):
            fail("edge endpoints", edge=(u, v))
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    if not all(POP[row] == 3 for row in adj):
        fail("not cubic", degrees=[POP[row] for row in adj])
    return adj


def connected_after(adj0, edges, dropped):
    adj = list(adj0)
    for idx in dropped:
        u, v = edges[idx]
        adj[u] &= ~(1 << v)
        adj[v] &= ~(1 << u)
    seen = todo = 1
    while todo:
        bit = todo & -todo
        todo ^= bit
        vertex = bit.bit_length() - 1
        new = adj[vertex] & ~seen
        seen |= new
        todo |= new
    return seen == FULL


def automorphisms(adj):
    result = []

    def extend(vertex, used, image):
        if vertex == 10:
            result.append(tuple(image))
            return
        required = 0
        for earlier in range(vertex):
            if (adj[vertex] >> earlier) & 1:
                required |= 1 << image[earlier]
        for target in range(10):
            if not ((used >> target) & 1) and (adj[target] & used) == required:
                image.append(target)
                extend(vertex + 1, used | (1 << target), image)
                image.pop()

    extend(0, 0, [])
    if not result:
        fail("automorphism enumeration empty")
    return result


@lru_cache(None)
def labelled_graphs(degrees):
    """Labelled simple graphs with the given sorted residual degree sequence."""
    if not degrees or degrees[-1] == 0:
        return 1
    degree = degrees[-1]
    total = 0
    for neighbours in combinations(range(len(degrees) - 1), degree):
        rest = list(degrees[:-1])
        for idx in neighbours:
            rest[idx] -= 1
        if min(rest, default=0) >= 0:
            total += labelled_graphs(tuple(sorted(rest)))
    return total


def plane_data(terms, q, degree):
    """Return F_k(q) and its gradient at q from the surviving k-sets."""
    if len(q) != 15 or min(q) <= 0:
        fail("anchor coordinates", q=q)
    value = 0
    grad = [0] * 15
    for subset in terms:
        product = 1
        for idx in subset:
            product *= q[idx]
        value += product
        for idx in subset:
            assert product % q[idx] == 0
            grad[idx] += product // q[idx]
    if sum(q[i] * grad[i] for i in range(15)) != degree * value \
            or value <= 0:
        fail("Euler identity", degree=degree, value=value)
    return value, grad


# ------------------------------------------------------------
# Exact polynomial positivity
# ------------------------------------------------------------

def trim(poly):
    poly = list(poly)
    while poly and poly[-1] == 0:
        poly.pop()
    return poly


def derivative(poly):
    return trim([poly[i] * i for i in range(1, len(poly))])


def poly_divmod(a, b):
    a = [F(x) for x in a]
    b = trim([F(x) for x in b])
    assert b
    if len(a) < len(b):
        return [F(0)], trim(a)
    quotient = [F(0)] * (len(a) - len(b) + 1)
    while len(a) >= len(b) and a:
        shift = len(a) - len(b)
        coeff = a[-1] / b[-1]
        quotient[shift] = coeff
        for idx, bi in enumerate(b):
            a[shift + idx] -= coeff * bi
        a = trim(a)
    return trim(quotient), a


def sign_variations(values):
    nonzero = [x for x in values if x != 0]
    return sum(1 for x, y in zip(nonzero, nonzero[1:])
               if (x > 0) != (y > 0))


def sturm_positive_roots(coeffs):
    """Number of distinct positive real roots of a rational polynomial."""
    poly = trim([F(c) for c in coeffs])
    if len(poly) <= 1:
        return 0
    sequence = [poly, derivative(poly)]
    while True:
        _, remainder = poly_divmod(sequence[-2], sequence[-1])
        remainder = trim([-x for x in remainder])
        if not remainder:
            break
        sequence.append(remainder)
    at_zero = sign_variations([p[0] if p else F(0) for p in sequence])
    at_infinity = sign_variations([p[-1] for p in sequence])
    return at_zero - at_infinity


def clear_denominators(poly):
    fractions = [F(c) for c in poly]
    lcm = 1
    for c in fractions:
        lcm = lcm * c.denominator // gcd(lcm, c.denominator)
    return [int(c * lcm) for c in fractions]


def polynomial_status(poly):
    ints = clear_denominators(poly)
    positive_constant = ints[0] > 0
    positive_leading = ints[-1] > 0
    roots = sturm_positive_roots(ints)
    ok = positive_constant and positive_leading and roots == 0
    return ok, positive_constant, positive_leading, roots, ints


def require_positive(label, poly):
    ok, pc, pl, roots, ints = polynomial_status(poly)
    if not ok:
        fail("final polynomial not strictly positive",
             label=label, poly=poly, cleared=ints,
             positive_constant=pc, positive_leading=pl,
             positive_roots=roots)
    return ints


# ------------------------------------------------------------
# Cubic ceiling
# ------------------------------------------------------------

def cubic_ceiling(m):
    b, r = divmod(m, 15)
    t = F(m, 15)
    w = F(2) + F(r * (15 - r), 15)
    if not (w < t * t and w + 2 < 10 * t * t):
        fail("cubic ceiling domain", m=m, t=str(t), w=str(w))
    options = []
    for shift, count in ((-1, r + 1), (2, r - 2)):
        if 0 <= count <= 14:
            lengths = [b + shift] + [b + 1] * count + [b] * (14 - count)
            if (len(lengths) != 15 or sum(lengths) != m
                    or sum((F(a) - t) ** 2 for a in lengths) != w):
                fail("cubic profile mismatch", m=m, shift=shift, count=count)
            cube_sum = sum(abs(F(a) - t) ** 3 for a in lengths)
            options.append(445 * t ** 3 - F(11, 2) * t * w + cube_sum)
    u = w + 2
    cube = u ** 3
    scaled = (10 ** 18 * cube.numerator) // cube.denominator
    root = F(1 + isqrt(scaled), 10 ** 9)
    if not root * root > cube:
        fail("square-root upper bound", m=m, root=str(root), cube=str(cube))
    options.append(445 * t ** 3 - F(11, 2) * t * u + root)
    options.append(F(1310, 3) * t ** 3)
    value = max(options)
    return value.numerator // value.denominator


def main():
    started = time.time()
    print("odds-check start", flush=True)

    cores_doc = load_json("odds-cores.json")
    anchors_doc = load_json("odds-anchors.json")
    extra_doc = load_json("odds-extra.json")

    # ------------------------------------------------------------
    # 1. Cores, deletion sets, labelled census and edge orbits
    # ------------------------------------------------------------
    core_edges = {}
    claimed_counts = {}
    for item in cores_doc["cores"]:
        label = int(item["id"])
        if label in core_edges:
            fail("duplicate core label", label=label)
        edges = tuple((int(u), int(v)) for u, v in item["edges"])
        counts = {int(k): int(v)
                  for k, v in item["connected_deletion_counts"].items()}
        if set(counts) != {3, 4, 5, 6}:
            fail("count keys", core=label, keys=sorted(counts))
        core_edges[label] = edges
        claimed_counts[label] = counts

    labels = sorted(core_edges)
    rivals = [h for h in labels if h != 0]
    if len(labels) != 14 or len(rivals) != 13:
        fail("core inventory", labels=labels)

    pairs = list(combinations(range(5), 2))
    petersen_edges = tuple(
        (u, v) for u, v in combinations(range(10), 2)
        if set(pairs[u]).isdisjoint(pairs[v]))
    if core_edges[0] != petersen_edges:
        fail("Petersen labelled edge order", got=core_edges[0])

    adjacency_by_core = {}
    for h in labels:
        adj = adjacency(core_edges[h])
        adjacency_by_core[h] = adj
        for pair in combinations(range(15), 2):
            if not connected_after(adj, core_edges[h], pair):
                fail("core not three-edge-connected", core=h, pair=pair)
    print("14 labelled cores are simple cubic and three-edge-connected; "
          "Petersen order matches disjoint-pair labelling", flush=True)

    surviving = {}
    for h in labels:
        adj = adjacency_by_core[h]
        edges = core_edges[h]
        for k in (3, 4, 5, 6):
            target = claimed_counts[h][k]
            terms = tuple(
                subset for subset in combinations(range(15), k)
                if connected_after(adj, edges, subset))
            if len(terms) != target:
                fail("survivor count mismatch", core=h, degree=k,
                     got=len(terms), claimed=target)
            surviving[h, k] = terms
    print("connected deletion counts match all 14 x 4 inputs; "
          "sets recomputed:", sum(len(surviving[h, k])
                                  for h in labels for k in (3, 4, 5, 6)),
          flush=True)

    all_graphs = labelled_graphs((3,) * 10)
    disconnected = comb(10, 4) * labelled_graphs((3,) * 6)
    rest_degrees = labelled_graphs((2, 2, 3, 3, 3, 3))
    same_degrees = labelled_graphs((1, 3, 3, 3, 3, 3))
    singled = comb(10, 4) * 6 * (
        comb(6, 2) * 2 * rest_degrees + 6 * same_degrees)
    paired = comb(10, 4) * comb(6, 4) // 2 * 6 * 6 * 6
    coverage = all_graphs - disconnected - singled + paired
    census = (all_graphs, disconnected, rest_degrees, same_degrees,
              singled, paired, coverage)
    if census != (11180820, 14700, 54, 30, 2268000, 340200, 9238320):
        fail("labelled census", got=census)

    orbit_representatives = {}
    signed_signatures = set()
    automorphism_mass = 0
    for h in labels:
        auts = automorphisms(adjacency_by_core[h])
        order = len(auts)
        if factorial(10) % order:
            fail("automorphism order", core=h, order=order)
        automorphism_mass += factorial(10) // order
        signature = tuple(len(surviving[h, k]) for k in (3, 4, 5, 6))
        if signature in signed_signatures:
            fail("duplicate core signature", core=h, signature=signature)
        signed_signatures.add(signature)

        index = {edge: idx for idx, edge in enumerate(core_edges[h])}
        images = [set() for _ in range(15)]
        for perm in auts:
            for idx, (u, v) in enumerate(core_edges[h]):
                images[idx].add(index[tuple(sorted((perm[u], perm[v])))])
        seen_edges = set()
        representatives = []
        for idx in range(15):
            if idx not in seen_edges:
                orbit = images[idx]
                if not orbit or any(images[other] != orbit for other in orbit):
                    fail("edge orbit closure", core=h, edge=idx)
                representative = min(orbit)
                representatives.append(representative)
                seen_edges |= orbit
        if seen_edges != set(range(15)):
            fail("edge orbit coverage", core=h, seen=sorted(seen_edges))
        orbit_representatives[h] = sorted(representatives)

    if automorphism_mass != coverage or coverage != 9238320:
        fail("automorphism mass", mass=automorphism_mass, coverage=coverage)
    print("labelled census: all=%d disconnected=%d rest=%d same=%d "
          "singled=%d paired=%d coverage=%d aut_mass=%d signatures=%d"
          % (all_graphs, disconnected, rest_degrees, same_degrees, singled,
             paired, coverage, automorphism_mass, len(signed_signatures)),
          flush=True)
    print("edge orbit representatives: core5=%s core6=%s core16=%s core17=%s"
          % (orbit_representatives[5], orbit_representatives[6],
             orbit_representatives[16], orbit_representatives[17]),
          flush=True)

    # ------------------------------------------------------------
    # 2. Thirty-nine baseline anchors and exact order
    # ------------------------------------------------------------
    base_planes = {}
    base_ceilings = {}
    seen_keys = set()
    for anchor in anchors_doc["anchors"]:
        h = int(anchor["core"])
        k = int(anchor["degree"])
        logged = int(anchor["ceiling_millionths"])
        q = [int(z) for z in anchor["q"]]
        if h not in rivals or k not in (4, 5, 6) or len(q) != 15 \
                or min(q) <= 0:
            fail("baseline anchor header", core=h, degree=k)
        if (h, k) in seen_keys:
            fail("duplicate baseline anchor", core=h, degree=k)
        seen_keys.add((h, k))
        value, grad = plane_data(surviving[h, k], q, k)
        denominator = (k ** k) * (value ** (k - 1))
        numerator = (15 * max(grad)) ** k
        recomputed = (10 ** 6 * numerator + denominator - 1) // denominator
        if recomputed != logged:
            fail("baseline ceiling mismatch", core=h, degree=k,
                 logged=logged, recomputed=recomputed)
        if not (recomputed * denominator >= 10 ** 6 * numerator
                and (recomputed - 1) * denominator < 10 ** 6 * numerator):
            fail("baseline ceiling rounding bracket", core=h, degree=k)
        base_planes[h, k] = (grad, denominator)
        base_ceilings[h, k] = recomputed
    if seen_keys != {(h, k) for h in rivals for k in (4, 5, 6)}:
        fail("baseline anchor inventory", count=len(seen_keys))

    common_ceiling = {}
    for k in (4, 5, 6):
        values = {h: base_ceilings[h, k] for h in rivals}
        maximum = max(values.values())
        argmax = [h for h in rivals if values[h] == maximum]
        if argmax != [5]:
            fail("common ceiling argmax", degree=k, argmax=argmax,
                 maximum=maximum)
        common_ceiling[k] = maximum
        print("degree %d common ceiling %d (core 5), t^k coefficient %.6f"
              % (k, maximum, maximum / 1e6), flush=True)

    def scalar_gt(h1, h2, k):
        g1, d1 = base_planes[h1, k]
        g2, d2 = base_planes[h2, k]
        return (15 * max(g1)) ** k * d2 > (15 * max(g2)) ** k * d1

    remaining_rivals = [h for h in rivals if h not in (5, 6, 16, 17)]
    for k in (4, 5, 6):
        rounded = {h: base_ceilings[h, k] for h in rivals}
        if not (rounded[5] > rounded[6] > max(rounded[16], rounded[17])):
            fail("rounded ceiling order 5 > 6 > 16,17", degree=k)
        if not scalar_gt(5, 6, k):
            fail("exact order 5 > 6", degree=k)
        for h in rivals:
            if h != 5 and not scalar_gt(5, h, k):
                fail("core 5 does not dominate rival", degree=k, other=h)
            if h not in (5, 6) and not scalar_gt(6, h, k):
                fail("core 6 does not dominate rival", degree=k, other=h)
        for h in remaining_rivals:
            if not scalar_gt(16, h, k):
                fail("core 16 does not dominate remaining rival",
                     degree=k, other=h)
        if scalar_gt(17, 16, k):
            fail("core 17 exceeds core 16", degree=k)
        relation_16_17 = (
            "16 > 17" if scalar_gt(16, 17, k) else
            "17 > 16" if scalar_gt(17, 16, k) else "equal")
        print("degree %d exact order: 5 > all others, 6 > all except 5, "
              "16 > remaining rivals; 16 vs 17: %s"
              % (k, relation_16_17), flush=True)
        if not scalar_gt(17, 12, k):
            print("degree %d note: core 17 does not dominate core 12; "
                  "core 16 is the transfer hub" % k, flush=True)
    print("39 baseline anchors bound; Euler gradients and ceilings "
          "recomputed", flush=True)

    # ------------------------------------------------------------
    # 3. The 168 auxiliary anchors
    # ------------------------------------------------------------
    extra_planes = {}
    marked_edges = {}
    extra_count = 0
    seen_extra = set()
    for anchor in extra_doc["anchors"]:
        h = int(anchor["core"])
        k = int(anchor["degree"])
        edge = int(anchor["edge"])
        scale = int(anchor["scale_ten_millionths"])
        q = [int(z) for z in anchor["q"]]
        extra_count += 1
        if (h not in (5, 6, 16, 17) or k not in (4, 5, 6)
                or not (0 <= edge < 15) or scale not in (42, 60, 138, 163)):
            fail("auxiliary anchor header", core=h, degree=k, edge=edge,
                 scale=scale)
        if len(q) != 15 or min(q) <= 0 or q[edge] != scale * 10 ** 7:
            fail("auxiliary anchor binding", core=h, degree=k, edge=edge,
                 scale=scale)
        if (h, k, edge, scale) in seen_extra:
            fail("duplicate auxiliary anchor", core=h, degree=k, edge=edge,
                 scale=scale)
        seen_extra.add((h, k, edge, scale))
        value, grad = plane_data(surviving[h, k], q, k)
        denominator = (k ** k) * (value ** (k - 1))
        extra_planes.setdefault((h, k, edge), []).append(
            (scale, grad, denominator))
        marked_edges.setdefault(h, set()).add(edge)

    if extra_count != 168:
        fail("auxiliary anchor count", count=extra_count)
    for h in (5, 6, 16, 17):
        if marked_edges.get(h, set()) != set(orbit_representatives[h]):
            fail("auxiliary marked edges differ from orbits", core=h,
                 marked=sorted(marked_edges.get(h, set())),
                 orbits=orbit_representatives[h])
        for k in (4, 5, 6):
            for edge in orbit_representatives[h]:
                scales = sorted(item[0] for item in extra_planes[h, k, edge])
                if scales != [42, 60, 138, 163]:
                    fail("auxiliary grid coverage", core=h, degree=k,
                         edge=edge, scales=scales)
    if set(marked_edges) != {5, 6, 16, 17} or \
            len(extra_planes) != 3 * (4 + 6 + 2 + 2):
        fail("auxiliary anchor inventory", cores=sorted(marked_edges),
             groups=len(extra_planes))
    print("168 auxiliary anchors bound; marked edges equal computed "
          "orbits; groups=%d" % len(extra_planes), flush=True)

    # ------------------------------------------------------------
    # 4. Uniform comparison for every m >= 70
    # ------------------------------------------------------------
    # The degree-three mean comparison uses the star envelope and its
    # exterior bound.  Degree 4, 5, 6 use the common ceilings above and
    # the elementary-symmetric bounds below.
    if not ((86 ** 3) * 16 < 3025 * (15 ** 3)):
        fail("cubic w^(3/2) global bound")
    if not (F(25, 3) * F(14, 3) ** 2 - F(11, 2) * F(56, 15) - 11 > 0):
        fail("exterior cubic dominance margin")
    exterior_min = (F(25, 3) * F(14, 3) ** 2
                    - F(89, 14) * F(56, 15)
                    - F(1, 2) / F(14, 3))
    middle_uniform = F(11) - F(6, 7) * F(56, 15) - F(171, 56)
    if not (exterior_min > F(23, 5) and middle_uniform > F(23, 5)):
        fail("degree-three uniform lower bound",
             exterior=str(exterior_min), middle=str(middle_uniform))

    N = {k: len(surviving[0, k]) for k in (3, 4, 5, 6)}
    if N != {3: 445, 4: 1230, 5: 2172, 6: 2000}:
        fail("Petersen deletion counts", got=N)
    if F(70, 15) != F(14, 3):
        fail("large-range threshold")
    c_bound = {2: F(28, 15), 3: F(1, 2), 4: F(1, 10), 5: F(2), 6: F(2)}
    for r in range(15):
        v = F(r * (15 - r), 15)
        if not (0 <= v <= F(56, 15)):
            fail("v range", remainder=r, v=str(v))
        high = F(15 - r, 15)
        low = F(-r, 15)
        power_sums = [None] + [
            r * high ** j + (15 - r) * low ** j for j in range(1, 7)]
        elementary = [F(1)] + [F(0)] * 6
        for entry, count in ((high, r), (low, 15 - r)):
            for _ in range(count):
                for j in range(6, 0, -1):
                    elementary[j] += entry * elementary[j - 1]
        if (power_sums[1] != 0 or elementary[1] != 0
                or elementary[2] != -v / 2
                or elementary[3] != power_sums[3] / 3):
            fail("elementary symmetric identities", remainder=r)
        if not (4 * elementary[3] ** 2 < 1
                and 12 * power_sums[3] ** 2 <= 25):
            fail("degree-three symmetric bounds", remainder=r)
        for j in range(2, 7):
            if abs(power_sums[j]) > v:
                fail("power-sum bound", remainder=r, order=j)
        if (elementary[4] != v * (7 * v / 5 - 2) / 8
                or elementary[4] < F(-1, 10)):
            fail("e4 identity or bound", remainder=r)
        if (elementary[5] != power_sums[5] / 5
                - v * power_sums[3] / 6
                or elementary[5] < -2):
            fail("e5 identity or bound", remainder=r)
        e6_formula = (-(v ** 3) / 48 + v * power_sums[4] / 8
                      + power_sums[3] ** 2 / 18 - power_sums[6] / 6)
        if elementary[6] != e6_formula or elementary[6] < -2:
            fail("e6 identity or bound", remainder=r)
        for j in range(2, 7):
            if not -elementary[j] <= c_bound[j]:
                fail("mean loss coefficient bound", remainder=r, order=j,
                     negative_e=str(-elementary[j]), bound=str(c_bound[j]))
        if not (F(11) - F(6, 7) * v - F(171, 56) > F(23, 5)):
            fail("degree-three middle lower bound", remainder=r)

    loss_bound = {}
    for k in (4, 5, 6):
        total = sum(
            F(comb(k, j)) * c_bound[j] * (F(3, 14) ** (j - 2))
            / comb(15, j) for j in range(2, k + 1))
        loss_bound[k] = N[k] * total
        limit = {4: 133, 5: 392, 6: 544}[k]
        if not loss_bound[k] <= limit:
            fail("mean loss uniform bound", degree=k,
                 value=str(loss_bound[k]), limit=limit)
        assert N[k] > F(common_ceiling[k], 10 ** 6)
        lower = ((N[k] - F(common_ceiling[k], 10 ** 6)) * F(14, 3) ** 2
                 - loss_bound[k])
        threshold = {4: F(-91), 5: F(73), 6: F(825)}[k]
        if not lower > threshold:
            fail("large-size degree lower bound", degree=k,
                 value=str(lower), threshold=str(threshold))
        print("large-range degree %d: mean loss <= %s <= %d; "
              "lower coefficient bound %s > %s"
              % (k, loss_bound[k], limit, lower, threshold), flush=True)

    if not (4 * 825 > 57 ** 2 and 4 * F(23, 5) * 73 > 36 ** 2
            and 57 + 36 - 91 == 2):
        fail("comparison quartic AM-GM margins")
    quartic = [F(5), F(23), F(-455), F(365), F(4125)]
    if not (quartic[0] > 0 and quartic[-1] > 0):
        fail("comparison quartic endpoints")
    quartic_roots = sturm_positive_roots(clear_denominators(quartic))
    if quartic_roots != 0:
        fail("comparison quartic has positive roots",
             positive_roots=quartic_roots)
    print("large-range m>=70 certificate: cubic coefficient > 23/5 in both "
          "middle and exterior regimes; quartic "
          "5+23z-455z^2+365z^3+4125z^4 has positive endpoints and 0 "
          "positive roots by exact Sturm; AM-GM margins exact", flush=True)

    # ------------------------------------------------------------
    # 5. Cubic ceilings and Petersen witness counts for 30 <= m <= 69
    # ------------------------------------------------------------
    mask_list = [int(mask) for mask in cores_doc["witness_masks"]]
    if len(mask_list) != 15:
        fail("witness mask count", count=len(mask_list))
    for remainder, mask in enumerate(mask_list):
        if bin(mask).count("1") != remainder:
            fail("witness mask popcount", remainder=remainder, mask=mask)

    cubic_ceiling_values = {m: cubic_ceiling(m) for m in range(30, 70)}
    if cubic_ceiling_values[36] != 6083:
        fail("cubic ceiling at 36", got=cubic_ceiling_values[36])

    witness = {}
    for m in range(30, 70):
        b, r = divmod(m, 15)
        lengths = [b + ((mask_list[r] >> i) & 1) for i in range(15)]
        if sum(lengths) != m:
            fail("witness total length", m=m, total=sum(lengths))
        for k in (3, 4, 5, 6):
            total = 0
            for subset in surviving[0, k]:
                product = 1
                for idx in subset:
                    product *= lengths[idx]
                total += product
            witness[m, k] = total
    if witness[36, 3] != 6102 or \
            witness[36, 3] - cubic_ceiling_values[36] != 19:
        fail("Petersen witness at 36", w3=witness[36, 3],
             ceiling=cubic_ceiling_values[36])
    print("cubic ceilings computed for m=30..69; at m=36 ceiling=%d, "
          "witness W3=%d, gap=%d"
          % (cubic_ceiling_values[36], witness[36, 3],
             witness[36, 3] - cubic_ceiling_values[36]), flush=True)

    # ------------------------------------------------------------
    # 6. Finite schedule: 69 attempts, 251 positive polynomials
    # ------------------------------------------------------------
    split_sizes = {}
    for key, values in cores_doc["split_sizes"].items():
        split_sizes[int(key)] = [int(z) for z in values]
    for h in rivals:
        if h not in (5, 6) and split_sizes.get(h):
            fail("unexpected split core", core=h)
    if split_sizes.get(5) != list(range(32, 43)) + list(range(51, 55)):
        fail("split list core 5", got=split_sizes.get(5))
    if split_sizes.get(6) != list(range(33, 40)):
        fail("split list core 6", got=split_sizes.get(6))

    def unrestricted_bound(h, k, m):
        grad, denominator = base_planes[h, k]
        numerator = m * max(grad)
        if numerator <= 0:
            fail("nonpositive unrestricted numerator", core=h, degree=k, m=m)
        return numerator ** k // denominator

    def interval_bound(plane, k, m, edge, low, high):
        grad, denominator = plane
        others = max(grad[j] for j in range(15) if j != edge)
        numerator = max(grad[edge] * low + others * (m - low),
                        grad[edge] * high + others * (m - high))
        if numerator <= 0:
            fail("nonpositive interval numerator", degree=k, m=m,
                 edge=edge, low=low, high=high)
        return numerator ** k // denominator

    def final_polynomial(m, upper):
        return [1,
                witness[m, 3] - cubic_ceiling_values[m],
                witness[m, 4] - upper[4],
                witness[m, 5] - upper[5],
                witness[m, 6] - upper[6]]

    attempts = []
    for m in range(30, 70):
        attempts.append((5, m, m not in split_sizes[5]))
    for m in split_sizes[5]:
        attempts.append((6, m, m not in split_sizes[6]))
    for h in (16, 17):
        for m in split_sizes[6]:
            attempts.append((h, m, True))
    if len(attempts) != 69:
        fail("unrestricted attempt count", count=len(attempts))

    unrestricted_successes = []
    unrestricted_failures = []
    for h, m, needs_success in attempts:
        upper = {k: unrestricted_bound(h, k, m) for k in (4, 5, 6)}
        poly = final_polynomial(m, upper)
        ok, pc, pl, roots, ints = polynomial_status(poly)
        if needs_success:
            if not ok:
                fail("required unrestricted positive failed", core=h, m=m,
                     poly=poly, cleared=ints, positive_constant=pc,
                     positive_leading=pl, positive_roots=roots)
            unrestricted_successes.append((h, m))
        else:
            if ok:
                fail("prescribed split position unexpectedly positive",
                     core=h, m=m, poly=poly)
            unrestricted_failures.append((h, m))

    failed_core5 = [m for h, m in unrestricted_failures if h == 5]
    failed_core6 = [m for h, m in unrestricted_failures if h == 6]
    if failed_core5 != split_sizes[5] or failed_core6 != split_sizes[6]:
        fail("unrestricted failure positions", core5=failed_core5,
             core6=failed_core6)
    if len(unrestricted_successes) != 47 or len(unrestricted_failures) != 22:
        fail("unrestricted outcome counts",
             successes=len(unrestricted_successes),
             failures=len(unrestricted_failures))
    print("69 unrestricted attempts: 47 required positives and 22 "
          "prescribed failures (core 5: %d, core 6: %d)"
          % (len(failed_core5), len(failed_core6)), flush=True)

    split_polynomials = 0
    for h in (5, 6):
        representatives = orbit_representatives[h]
        if len(representatives) != (4 if h == 5 else 6):
            fail("split orbit count", core=h, orbits=representatives)
        for m in split_sizes[h]:
            b, _ = divmod(m, 15)
            intervals = [(0, b - 1), (b + 2, m)]
            if not (0 <= b - 1 and b + 2 <= m):
                fail("empty split interval", core=h, m=m)
            for edge in representatives:
                for low, high in intervals:
                    upper = {}
                    for k in (4, 5, 6):
                        value = interval_bound(base_planes[h, k], k, m,
                                               edge, low, high)
                        for _, grad, denominator in extra_planes[h, k, edge]:
                            candidate = interval_bound(
                                (grad, denominator), k, m, edge, low, high)
                            if candidate < value:
                                value = candidate
                        upper[k] = value
                    poly = final_polynomial(m, upper)
                    require_positive(("split", h, m, edge, low, high), poly)
                    split_polynomials += 1

    if split_polynomials != 15 * 4 * 2 + 7 * 6 * 2 \
            or split_polynomials != 204:
        fail("split polynomial count", count=split_polynomials)
    total_positive = len(unrestricted_successes) + split_polynomials
    if total_positive != 251:
        fail("total final polynomial count", count=total_positive)
    print("22 split cases complete: %d orbit-interval final quartics "
          "strictly positive by exact Sturm; %d final polynomials total"
          % (split_polynomials, total_positive), flush=True)
    print("elapsed_wall=%.3fs PASS" % (time.time() - started), flush=True)


if __name__ == "__main__":
    main()
