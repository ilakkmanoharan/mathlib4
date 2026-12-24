/-
SG-04: Schwarzschild horizon algebra and sign regimes
Classification: Lean candidate

In geometric units G=c=1 and M>0, f(r)=1−2M/r for r>0. f=0 iff r=2M; outside f>0 and inside f<0. The coordinate zero alone is not a global event-horizon proof—use Kruskal extension. Integer algebra certificate proves signs of the numerator r−2m; denominator positivity is an external hypothesis.

Acceptance criteria: Compile numerator sign lemmas and audit axioms; derive rational/real quotient positivity and global causal interpretation separately.
-/
import Std
namespace SG04
theorem horizon_zero (r m : Int) : r - 2*m = 0 ↔ r = 2*m := by omega
theorem exterior_positive (r m : Int) (h : 2*m < r) : 0 < r-2*m := by omega
theorem interior_negative (r m : Int) (h : r < 2*m) : r-2*m < 0 := by omega
#print axioms horizon_zero
#print axioms exterior_positive
#print axioms interior_negative
end SG04
