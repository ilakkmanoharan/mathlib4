import Std
namespace SG08
/-- Integer-scaled numerator of the radial null stress at a smooth throat. -/
theorem flareout_negative_numerator (numerator denominator : Int)
    (h : numerator < denominator) : numerator - denominator < 0 := by
  omega
#print axioms flareout_negative_numerator
end SG08
