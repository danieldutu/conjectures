"""Unit tests.  Run from the repository root:

    python3 -B pinwheel/test_pinwheel.py

Small deterministic cases only, plus the (20, 22) threshold pair.
"""
import json
import os
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import core  # noqa: E402


def word_ok(periods, prefix, cycle):
    s1 = core.simulate(periods, prefix)
    s2 = core.simulate(periods, prefix + cycle)
    if s1 is None or s1 != s2:
        return False
    gaps = core.cyclic_gaps(cycle)
    return all(lab in gaps and max(gaps[lab]) <= periods[lab]
               for lab in range(len(periods)))


class TestTransitions(unittest.TestCase):
    def test_wildcard_invalid_keeps_task_moves(self):
        # From (1, 0) with periods (2, 3) the wildcard is illegal
        # (age 0 would reach 2); task moves must still be offered.
        outs = dict(core.successors((1, 0), (2, 3), wildcard=True))
        self.assertNotIn(-1, outs)
        self.assertEqual(outs[0], (0, 1))

    def test_reset_and_increment(self):
        outs = dict(core.successors((1, 2, 0), (3, 4, 5)))
        self.assertEqual(outs[0], (0, 3, 1))
        self.assertEqual(outs[2], (2, 3, 0))


class TestFindCycle(unittest.TestCase):
    def test_small_feasible(self):
        r = core.find_cycle((2, 3))
        self.assertIsNotNone(r)
        self.assertTrue(word_ok((2, 3), r[0], r[1]))

    def test_density_infeasible(self):
        self.assertIsNone(core.find_cycle((3, 4, 5, 5, 5, 5)))

    def test_threshold_35_36(self):
        self.assertIsNone(core.find_cycle((3, 4, 5, 20, 22, 35)))
        r = core.find_cycle((3, 4, 5, 20, 22, 36))
        self.assertIsNotNone(r)
        self.assertTrue(word_ok((3, 4, 5, 20, 22, 36), r[0], r[1]))


class TestWildcard(unittest.TestCase):
    def test_negative_small(self):
        self.assertIsNone(core.wildcard_witness((3, 4, 5, 5, 5)))

    def test_positive_walk_gaps(self):
        walk = core.wildcard_witness((3, 4, 5, 20, 22))
        self.assertIsNotNone(walk)
        self.assertIn(-1, walk)
        gaps = core.cyclic_gaps(walk)
        periods = (3, 4, 5, 20, 22)
        for lab in range(5):
            self.assertIn(lab, gaps)
            self.assertLessEqual(max(gaps[lab]), periods[lab])

    def test_counterexample_construction(self):
        # Tail (20, 22): wildcard-positive for the five tracked tasks;
        # the construction must give a valid six-task cyclic word whose
        # periods clip back to (3, 4, 5, 20, 22, 36).
        walk = core.wildcard_witness((3, 4, 5, 20, 22))
        original, clipped_p, word = \
            core.counterexample_from_wildcard(20, 22, walk)
        self.assertEqual(clipped_p, (3, 4, 5, 20, 22, 36))
        self.assertEqual(core.clipped(original), clipped_p)
        gaps = core.cyclic_gaps(word)
        for lab in range(6):
            self.assertIn(lab, gaps)
            self.assertLessEqual(max(gaps[lab]), original[lab])


class TestNegativeCertificates(unittest.TestCase):
    def test_ordinary_cert(self):
        cert = core.negative_certificate((3, 4, 5, 5, 5, 36))
        ok, _msg = core.check_negative_certificate(cert)
        self.assertTrue(ok)

    def test_wildcard_cert(self):
        cert = core.negative_certificate((3, 4, 5, 5, 5), wildcard=True)
        ok, _msg = core.check_negative_certificate(cert)
        self.assertTrue(ok)

    def test_positive_raises(self):
        with self.assertRaises(ValueError):
            core.negative_certificate((2, 3))


class TestEvidence(unittest.TestCase):
    def test_evidence_words_and_coverage(self):
        path = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                            "evidence.json")
        if not os.path.exists(path):
            self.skipTest("evidence.json not generated yet")
        with open(path) as fh:
            ev = json.load(fh)
        self.assertEqual(ev["tail_count"], 528)
        self.assertIsNone(ev["falsified"])
        covered = 0
        for row in ev["rows"]:
            u = row["u"]
            v_star = row["least_feasible_v"]
            if v_star is not None:
                periods = (3, 4, 5, u, v_star, 36)
                w = row["word"]
                self.assertTrue(
                    word_ok(periods, w["prefix"], w["cycle"]),
                    "word fails at u=%d" % u)
                covered += 37 - v_star  # feasible tails v >= v_star
                covered += v_star - u   # inherited tails u <= v < v_star
            else:
                covered += 37 - u
            if row["maximal_infeasible"] is not None:
                self.assertIsNotNone(row["maximal_infeasible"]["wildcard"])
        self.assertEqual(covered, 528)


if __name__ == "__main__":
    unittest.main(verbosity=2)
