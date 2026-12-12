"""Unit tests for the fourth cutoff. Run python3 -B deletion/test_deletion_search.py."""

import itertools
import unittest

import deletion_check
from deletion_exact import delta_value, max_code_naive, solve_delta, solve_generic
from deletion_model import (
    admissible_words,
    construction_words,
    deletions,
    distinct_partitions_q,
    is_code,
    position_sum,
    support_of,
    top_layer,
    word_of_support,
)
from deletion_solve import solve_one


class TestModel(unittest.TestCase):
    def test_q_values(self):
        expected = {8: 6, 9: 8, 10: 10, 11: 12, 12: 15, 13: 18}
        for m, q in expected.items():
            self.assertEqual(distinct_partitions_q(m), q)
            self.assertEqual(deletion_check.count_distinct_partitions(m), q)

    def test_encoding_and_deletions(self):
        self.assertEqual(word_of_support(4, (1, 3, 4)), "1011")
        self.assertEqual(support_of("1011"), (1, 3, 4))
        self.assertEqual(position_sum("1011"), 8)
        self.assertEqual(deletions("1011"),
                         frozenset({"011", "111", "101"}))
        self.assertEqual(deletions("1100"), frozenset({"100", "110"}))

    def test_top_layer_size(self):
        for n in range(4, 11):
            self.assertEqual(len(top_layer(n)),
                             distinct_partitions_q(n + 4) - 5)

    def test_construction_is_code(self):
        for n in range(4, 10):
            words = construction_words(n)
            self.assertEqual(len(words), distinct_partitions_q(n + 4) - 3)
            self.assertTrue(is_code(words))
            self.assertTrue(deletion_check.pair_ok(words, n))
        self.assertEqual(construction_words(4), ["0000", "1100", "1011"])

    def test_lcs_characterization(self):
        n = 4
        words = admissible_words(n)
        for a, b in itertools.combinations(words, 2):
            share = bool(deletions(a) & deletions(b))
            self.assertEqual(
                share, deletion_check.lcs_length(a, b) == n - 1, (a, b))

    def test_parent_increment_lemma(self):
        for n in (4, 5, 6):
            for bits in itertools.product("01", repeat=n - 1):
                y = "".join(bits)
                parents = set()
                for pos in range(n):
                    for bit in "01":
                        parents.add(y[:pos] + bit + y[pos:])
                increments = {position_sum(p) - position_sum(y)
                              for p in parents}
                self.assertEqual(increments, set(range(n + 1)), y)


class TestSolvers(unittest.TestCase):
    def test_generic_optima_small(self):
        for n, predicted in ((4, 3), (5, 5), (6, 7)):
            result = solve_generic(n)
            self.assertEqual(result["status"], "proven")
            self.assertEqual(result["optimum"], predicted)
            self.assertEqual(len(result["best_words"]), predicted)
            self.assertTrue(is_code(result["best_words"]))

    def test_naive_agrees(self):
        for n in (4, 5):
            size, words = max_code_naive(n)
            self.assertEqual(size, distinct_partitions_q(n + 4) - 3)
            self.assertTrue(is_code(words))
            self.assertTrue(deletion_check.pair_ok(words, n))

    def test_delta_solver(self):
        for n in (4, 5, 6, 7, 8):
            result = solve_delta(n)
            self.assertEqual(result["status"], "proven", n)
            self.assertEqual(result["delta"], 2, n)
            self.assertEqual(
                len(top_layer(n)) + result["delta"],
                distinct_partitions_q(n + 4) - 3)
        value, blocked = delta_value(["0" * 6, "110000"], 6)
        self.assertEqual((value, blocked), (2, 0))

    def test_determinism(self):
        first = solve_generic(5)
        second = solve_generic(5)
        self.assertEqual(first["best_words"], second["best_words"])
        self.assertEqual(first["nodes"], second["nodes"])

    def test_checker_accepts_solver_entry(self):
        for n in (4, 5):
            entry = solve_one(n, 2000000, 400000, True)
            self.assertEqual(deletion_check.check_entry(entry), [])


if __name__ == "__main__":
    unittest.main()
