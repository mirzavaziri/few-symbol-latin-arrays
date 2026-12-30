import os
import random
import sys
import unittest

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import few_symbol_latin_arrays as L  # noqa: E402


class TestLatinArrays(unittest.TestCase):
    def test_menage_numbers(self):
        self.assertEqual([L.U(s) for s in range(11)], [2, -1, 0, 1, 2, 13, 80, 579, 4738, 43387, 439792])

    def test_double_derangements(self):
        e = tuple(range(6))
        self.assertEqual(L.count_avoid(6, [e, (1, 2, 0, 4, 5, 3)]), 82)
        self.assertEqual(L.D_type((3, 3)), 82)
        self.assertEqual(L.count_avoid(8, [tuple(range(8)), (1, 0, 3, 2, 5, 4, 7, 6)]), 4752)
        self.assertEqual(L.D_type((3, 1, 1)), 19)

    def test_signed_sum_random(self):
        rng = random.Random(1)
        for _ in range(40):
            n = rng.randint(2, 6)
            x = list(range(n)); rng.shuffle(x)
            y = list(range(n)); rng.shuffle(y)
            self.assertEqual(L.D_signed(tuple(x), tuple(y)), L.count_avoid(n, [tuple(x), tuple(y)]))

    def test_three_line_rectangles(self):
        self.assertEqual([L.R3(n) for n in range(3, 9)], [2, 24, 552, 21280, 1073760, 70299264])

    def test_phi(self):
        self.assertEqual([L.Phi(e, 7) for e in range(8)], [32, -2, 16, 20, 16, 9, 4, 1])
        self.assertEqual(L.Phi_lag(0, 8), 883)

    def test_fourth_symbol_example(self):
        e, y = (0, 1, 2, 3, 4), (1, 2, 3, 4, 0)
        self.assertEqual(L.count_avoid(5, [e, y, (2, 3, 4, 0, 1)]), 2)
        self.assertEqual(L.count_avoid(5, [e, y, (2, 0, 4, 1, 3)]), 4)

    def test_quick_run(self):
        L.RESULTS.clear()
        L.run(True)
        self.assertTrue(L.RESULTS and all(L.RESULTS))


if __name__ == '__main__':
    unittest.main()
