"""SG-12: exact finite-graph heat trace for a periodic product of cycles.
Lengths are model parameters, not spacetime measurements.
"""
import math
import random
import unittest

def eig_cycle(n, length):
    if n < 3 or length <= 0:
        raise ValueError("n >= 3 and length > 0 required")
    return [4*(n/length)**2*math.sin(math.pi*k/n)**2 for k in range(n)]

def dimension_cycle(n, length, t):
    if t <= 0:
        raise ValueError("t > 0 required")
    values = eig_cycle(n, length)
    weights = [math.exp(-t*v) for v in values]
    return 2*t*math.fsum(v*w for v,w in zip(values,weights))/math.fsum(weights)

def dimension_product(n,m,L,W,t):
    # Eigenvalues are additive; heat trace is multiplicative.
    return dimension_cycle(n,L,t)+dimension_cycle(m,W,t)

def report():
    for n,m in [(128,16),(256,32),(512,64)]:
        for t in [0.125,0.25,1,4,8,16,64,4096]:
            print(n,m,t,round(dimension_product(n,m,64,4,t),6),
                  round(dimension_product(n,n,64,64,t),6))
    rng=random.Random(20261224)
    print("short-axis sensitivity, t=8:")
    for _ in range(8):
        W=rng.uniform(3,5)
        print(round(W,4), round(dimension_product(256,32,64,W,8),6))

class SpectralTests(unittest.TestCase):
    def test_cycle_zero_mode(self):
        self.assertEqual(eig_cycle(16,4)[0],0)
    def test_intermediate_plateau(self):
        for n,m in [(128,16),(256,32),(512,64)]:
            for t in (4,8,16):
                self.assertLess(abs(dimension_product(n,m,64,4,t)-1),0.03)
                self.assertLess(abs(dimension_product(n,n,64,64,t)-2),0.06)
    def test_refinement(self):
        for t in (4,8,16):
            self.assertLess(abs(dimension_product(128,16,64,4,t)-
                                dimension_product(256,32,64,4,t)),0.03)
    def test_finite_size(self):
        self.assertLess(dimension_product(256,32,64,4,4096),1e-10)
    def test_sensitivity(self):
        rng=random.Random(20261224)
        for _ in range(8):
            W=rng.uniform(3,5)
            self.assertLess(abs(dimension_product(256,32,64,W,8)-1),0.03)
    def test_invalid(self):
        with self.assertRaises(ValueError):
            dimension_cycle(16,4,0)

if __name__ == "__main__":
    report()
    unittest.main()
