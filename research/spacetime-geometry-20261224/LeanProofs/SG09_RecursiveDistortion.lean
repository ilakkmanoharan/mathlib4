/-
SG-09: Recursive metric distortion and product control
Classification: Conditional reduction + Lean candidate

For a common manifold and positive-definite h_n with (1−ε_n)h_n≤h_{n+1}≤(1+ε_n)h_n, 0≤ε_n<1, iterate metric inequalities. Length and distance are bounded by products of sqrt(1±ε_n); summability gives finite nonzero bounds (for the lower product use log(1−ε)≥−2ε once ε≤1/2). A limit with uniform-form convergence is bi-Lipschitz. Core Lean certificate proves fixed positive integer growth-budget iteration, an abstract arithmetic precursor, not the infinite real product theorem.

Acceptance criteria: Compile finite recurrence; extend to variable multipliers, summable real budgets and metric-limit regularity.
-/
import Std
namespace SG09
theorem finite_growth_bound (a : Nat → Nat) (k : Nat)
    (h : ∀ n, a (n+1) ≤ k * a n) :
    ∀ n, a n ≤ k^n * a 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      a (n+1) ≤ k * a n := h n
      _ ≤ k * (k^n * a 0) := Nat.mul_le_mul_left k ih
      _ = k^(n+1) * a 0 := by
        simp [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
#print axioms finite_growth_bound
def growthBudget (k : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n+1 => k n * growthBudget k n

theorem variable_growth_bound (a k : Nat → Nat)
    (h : ∀ n, a (n+1) ≤ k n * a n) :
    ∀ n, a n ≤ growthBudget k n * a 0 := by
  intro n
  induction n with
  | zero => simp [growthBudget]
  | succ n ih =>
    calc
      a (n+1) ≤ k n * a n := h n
      _ ≤ k n * (growthBudget k n * a 0) := Nat.mul_le_mul_left (k n) ih
      _ = growthBudget k (n+1) * a 0 := by
        simp only [growthBudget, Nat.mul_assoc]

#print axioms variable_growth_bound
end SG09
