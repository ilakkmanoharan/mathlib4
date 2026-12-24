"""SG-13: dimensionless thin-lens mass-sheet counterexample."""
import math
import unittest

def point_images(beta,b):
    if b <= 0: raise ValueError("b must be positive")
    s=math.sqrt(beta*beta+4*b*b)
    return ((beta+s)/2,(beta-s)/2)

def psi(theta,b):
    return b*b*math.log(abs(theta))
def phi(theta,beta,b):
    return (theta-beta)**2/2-psi(theta,b)
def psi_sheet(theta,b,s):
    return s*psi(theta,b)+(1-s)*theta*theta/2
def phi_sheet(theta,beta,b,s):
    return (theta-s*beta)**2/2-psi_sheet(theta,b,s)

class LensingTests(unittest.TestCase):
    def test_images(self):
        for beta in (0.1,0.5,1.5):
            for s in (0.5,0.8,1):
                for theta in point_images(beta,1):
                    deflection=s/theta+(1-s)*theta
                    self.assertAlmostEqual(theta-deflection,s*beta,places=13)
    def test_delay_scaling(self):
        for beta in (0.1,0.5,1.5):
            a,b=point_images(beta,1)
            delay=phi(a,beta,1)-phi(b,beta,1)
            for s in (.5,.8,1):
                ds=phi_sheet(a,beta,1,s)-phi_sheet(b,beta,1,s)
                self.assertAlmostEqual(ds,s*delay,places=13)
    def test_distance_degeneracy(self):
        a,b=point_images(.5,1)
        dt=phi(a,.5,1)-phi(b,.5,1)
        for s in (.5,.8,1):
            ds=phi_sheet(a,.5,1,s)-phi_sheet(b,.5,1,s)
            self.assertAlmostEqual(120*dt,120/s*ds,places=11)

if __name__ == "__main__":
    unittest.main()
