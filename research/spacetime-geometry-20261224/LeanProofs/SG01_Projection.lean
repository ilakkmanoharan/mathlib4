/-
SG-01: Projection versus intrinsic path length
Classification: Lean candidate

For a polygonal path in Euclidean space the sum of segment lengths dominates the sum of absolute projected components, which in turn dominates net projected displacement. Isometric folding can preserve intrinsic length; projection is not intrinsic. Certificate represents nonnegative discrete segment costs, where each segment's projected component is bounded by its length. It proves the bound for a list, not the geometric triangle inequality itself.

Acceptance criteria: Review segment model; compile; extend to real-valued rectifiable curves and prove the projection inequality from the Euclidean norm.
-/
import Std
namespace SG01
def projected : List (Nat × Nat) → Nat
  | [] => 0
  | a :: t => a.1 + projected t
def intrinsic : List (Nat × Nat) → Nat
  | [] => 0
  | a :: t => a.2 + intrinsic t
theorem polygonal_projection_bound (xs : List (Nat × Nat))
    (h : ∀ a ∈ xs, a.1 ≤ a.2) : projected xs ≤ intrinsic xs := by
  induction xs with
  | nil => simp [projected, intrinsic]
  | cons a t ih =>
    have ha : a.1 ≤ a.2 := h a (by simp)
    have ht : ∀ b ∈ t, b.1 ≤ b.2 := by
      intro b hb
      exact h b (by simp [hb])
    have htail := ih ht
    simp only [projected, intrinsic]
    omega
#print axioms polygonal_projection_bound
end SG01
