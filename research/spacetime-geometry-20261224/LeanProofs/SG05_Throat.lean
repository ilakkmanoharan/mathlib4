/-
SG-05: Einstein–Rosen embedding has a minimum throat
Classification: Analytical proof + Lean candidate

On the Schwarzschild equatorial t=constant exterior slice, equate radial metric coefficients: 1+(dz/dr)²=(1−r_s/r)⁻¹, hence dz/dr=±√[r_s/(r−r_s)], and z=±2√[r_s(r−r_s)]. Thus 4r_s(r−r_s)=z² and the minimum r_s is reached at z=0. For r_s>0 the two embedding branches meet at a throat. The certificate encodes the normalized nonnegative radius offset z² over Nat, not the continuous metric or causal structure.

Acceptance criteria: Compile the normalized radius bound; verify real calculus and units; explicitly distinguish t=0 slice from a timelike bridge.
-/
import Std
namespace SG05
def normalizedRadius (rs z : Nat) : Nat := rs + z*z
theorem minimum_radius (rs z : Nat) : rs ≤ normalizedRadius rs z := by
  unfold normalizedRadius
  omega
theorem attained_throat (rs : Nat) : normalizedRadius rs 0 = rs := by
  simp [normalizedRadius]
theorem zero_offset_iff (rs z : Nat) : normalizedRadius rs z = rs ↔ z*z = 0 := by
  unfold normalizedRadius
  omega
#print axioms minimum_radius
#print axioms attained_throat
#print axioms zero_offset_iff
end SG05
