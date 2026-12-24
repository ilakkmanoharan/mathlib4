"""SG-15: geometric arc length, not an Einstein field equation solver."""
import math
import unittest

def wrinkle_length(D, A, wavelength, segments=4096):
    if D < 0 or wavelength <= 0 or segments < 1:
        raise ValueError("Require D >= 0, wavelength > 0, segments >= 1")
    q = 2 * math.pi * A / wavelength
    step = D / segments
    def integrand(x):
        return math.hypot(1.0, q * math.cos(2 * math.pi * x / wavelength))
    return step * (0.5 * (integrand(0) + integrand(D))
                   + math.fsum(integrand(i * step) for i in range(1, segments)))

class WrinkleTests(unittest.TestCase):
    def test_flat(self):
        self.assertAlmostEqual(wrinkle_length(100, 0, 10), 100)
    def test_bounds(self):
        for A in (0.1, 1, 5):
            L = wrinkle_length(50, A, 10)
            self.assertGreaterEqual(L, 50)
            self.assertLessEqual(L, 50 * math.hypot(1, 2 * math.pi * A / 10))
    def test_amplitude(self):
        self.assertLess(wrinkle_length(50, 1, 10), wrinkle_length(50, 2, 10))
    def test_refinement(self):
        self.assertAlmostEqual(wrinkle_length(17, 2, 9, 2048),
                               wrinkle_length(17, 2, 9, 4096), places=5)
    def test_invalid(self):
        with self.assertRaises(ValueError):
            wrinkle_length(10, 1, 0)

    def test_small_slope_bound(self):
        for A in (0.01,0.1,0.2):
            D=50
            a=2*math.pi*A/10
            L=wrinkle_length(D,A,10)/D
            remainder=1+a*a/4-L
            self.assertGreaterEqual(remainder,-1e-12)
            self.assertLessEqual(remainder,3*a**4/64+1e-12)
    def test_negative_amplitude(self):
        self.assertAlmostEqual(wrinkle_length(50,-2,10),wrinkle_length(50,2,10))
    def test_zero_span(self):
        self.assertEqual(wrinkle_length(0,2,10),0)

if __name__ == "__main__":
    unittest.main()
