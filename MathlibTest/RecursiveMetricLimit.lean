import Mathlib

/-!
# Pointwise limits of uniformly comparable metric kernels

RS-02, Recursive Spacetime Curvature and Spectral Dimension.
Research certificate candidate for Manoharan, *Recursive metric limits,
curvature blow-up and dimension stability* (2026),
https://doi.org/10.5281/zenodo.25619461.

The first results assume pointwise convergence. The extension derives
convergence from a vanishing relative tail bound and uniform comparison.
This does not establish that a particular geometric construction satisfies
the hypotheses, a Lorentzian metric, curvature convergence, or any physical statement. AI-assisted; independent review and Lean CI required.
-/

open Filter Topology

namespace SpacetimeResearch

/-- Unbundled axioms of a real-valued distance, on a fixed underlying set. -/
structure MetricKernel {X : Type*} (d : X → X → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ d x y
  diag : ∀ x, d x x = 0
  symmetric : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z
  separated : ∀ x y, x ≠ y → 0 < d x y

/-- Two-sided control survives pointwise limits. -/
theorem limit_comparison {X : Type*}
    (d : ℕ → X → X → ℝ) (dlim dref : X → X → ℝ) (c C : ℝ)
    (hlim : ∀ x y, Tendsto (fun n => d n x y) atTop (𝓝 (dlim x y)))
    (hlower : ∀ n x y, c * dref x y ≤ d n x y)
    (hupper : ∀ n x y, d n x y ≤ C * dref x y) :
    ∀ x y, c * dref x y ≤ dlim x y ∧ dlim x y ≤ C * dref x y := by
  intro x y
  exact ⟨ge_of_tendsto' (hlim x y) (fun n => hlower n x y),
    le_of_tendsto' (hlim x y) (fun n => hupper n x y)⟩

/-- If pointwise convergence and a positive lower comparison are known,
the limit is nondegenerate and has the metric axioms.
The uniform positive comparison is essential: metrics can otherwise collapse. -/
theorem metricKernel_limit {X : Type*}
    (d : ℕ → X → X → ℝ) (dlim dref : X → X → ℝ) (c C : ℝ)
    (hd : ∀ n, MetricKernel (d n))
    (href : MetricKernel dref) (hc : 0 < c)
    (hlim : ∀ x y, Tendsto (fun n => d n x y) atTop (𝓝 (dlim x y)))
    (hlower : ∀ n x y, c * dref x y ≤ d n x y)
    (hupper : ∀ n x y, d n x y ≤ C * dref x y) :
    MetricKernel dlim ∧
      (∀ x y, c * dref x y ≤ dlim x y ∧ dlim x y ≤ C * dref x y) := by
  have hb := limit_comparison d dlim dref c C hlim hlower hupper
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hb⟩
  · intro x y
    exact ge_of_tendsto' (hlim x y) (fun n => (hd n).nonneg x y)
  · intro x
    apply le_antisymm
    · exact le_of_tendsto' (hlim x x) (fun n => le_of_eq ((hd n).diag x))
    · exact ge_of_tendsto' (hlim x x) (fun n => le_of_eq ((hd n).diag x).symm)
  · intro x y
    apply le_antisymm
    · exact le_of_tendsto_of_tendsto' (hlim x y) (hlim y x)
        (fun n => le_of_eq ((hd n).symmetric x y))
    · exact le_of_tendsto_of_tendsto' (hlim y x) (hlim x y)
        (fun n => le_of_eq ((hd n).symmetric y x))
  · intro x y z
    exact le_of_tendsto_of_tendsto' (hlim x z) ((hlim x y).add (hlim y z))
      (fun n => (hd n).triangle x y z)
  · intro x y hxy
    exact lt_of_lt_of_le (mul_pos hc (href.separated x y hxy)) (hb x y).1

/-- The collapse threshold: the comparison factor must remain positive;
positive factors bounded below preserve separation. -/
theorem limit_separation {X : Type*}
    (dlim dref : X → X → ℝ) (c : ℝ) (hc : 0 < c)
    (href : MetricKernel dref)
    (h : ∀ x y, c * dref x y ≤ dlim x y)
    {x y : X} (hxy : x ≠ y) : 0 < dlim x y :=
  lt_of_lt_of_le (mul_pos hc (href.separated x y hxy)) (h x y)

#print axioms limit_comparison
#print axioms metricKernel_limit
#print axioms limit_separation

/-- Uniform relative tail errors tending to zero force convergence of each
pairwise distance on the fixed underlying set. -/
theorem exists_metricKernel_of_relative_tail {X : Type*}
    (d : ℕ → X → X → ℝ) (dref : X → X → ℝ) (c C : ℝ)
    (b : ℕ → ℝ)
    (hd : ∀ n, MetricKernel (d n))
    (href : MetricKernel dref) (hc : 0 < c)
    (hb : Tendsto b atTop (𝓝 0))
    (hlower : ∀ n x y, c * dref x y ≤ d n x y)
    (hupper : ∀ n x y, d n x y ≤ C * dref x y)
    (htail : ∀ n m x y, n ≤ m →
      dist (d n x y) (d m x y) ≤ b n * dref x y) :
    ∃ dlim : X → X → ℝ, MetricKernel dlim ∧
      (∀ x y, Tendsto (fun n => d n x y) atTop (𝓝 (dlim x y))) ∧
      (∀ x y, c * dref x y ≤ dlim x y ∧ dlim x y ≤ C * dref x y) ∧
      (∀ n x y, dist (d n x y) (dlim x y) ≤ b n * dref x y) := by
  classical
  have heach : ∀ x y, ∃ l : ℝ, Tendsto (fun n => d n x y) atTop (𝓝 l) := by
    intro x y
    apply cauchySeq_tendsto_of_complete
    apply cauchySeq_of_le_tendsto_0' (fun n => b n * dref x y)
    · intro n m hnm
      exact htail n m x y hnm
    · simpa only [zero_mul] using hb.mul_const (dref x y)
  choose dlim hlim using heach
  obtain ⟨hm, hcomp⟩ :=
    metricKernel_limit d dlim dref c C hd href hc hlim hlower hupper
  refine ⟨dlim, hm, hlim, hcomp, ?_⟩
  intro n x y
  have ht : Tendsto (fun m => dist (d n x y) (d m x y)) atTop
      (𝓝 (dist (d n x y) (dlim x y))) :=
    tendsto_const_nhds.dist (hlim x y)
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop n] with m hm'
  exact htail n m x y hm'

/-- Convert a symmetric multiplicative tail comparison into an additive
relative bound. This separates the analytic distortion budget from the
metric-limit theorem. -/
theorem relative_tail_of_ratio {X : Type*}
    (d : ℕ → X → X → ℝ) (dref : X → X → ℝ) (C : ℝ)
    (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n)
    (hupper : ∀ n x y, d n x y ≤ C * dref x y)
    (hratio : ∀ n m x y, n ≤ m →
      d n x y ≤ (1 + b n) * d m x y ∧
      d m x y ≤ (1 + b n) * d n x y) :
    ∀ n m x y, n ≤ m →
      dist (d n x y) (d m x y) ≤ (b n * C) * dref x y := by
  intro n m x y hnm
  obtain ⟨h₁, h₂⟩ := hratio n m x y hnm
  have hu₁ := mul_le_mul_of_nonneg_left (hupper n x y) (hb n)
  have hu₂ := mul_le_mul_of_nonneg_left (hupper m x y) (hb n)
  rw [Real.dist_eq, abs_le]
  constructor <;> nlinarith

#print axioms exists_metricKernel_of_relative_tail
#print axioms relative_tail_of_ratio

end SpacetimeResearch
