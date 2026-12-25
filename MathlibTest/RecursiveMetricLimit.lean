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


namespace SpacetimeResearch

open MeasureTheory
open scoped NNReal

/-- Pointwise quadratic-form comparison implies comparison of speeds. -/
theorem speed_of_quadratic_bound {q q' k : ℝ} (hk : 0 ≤ k)
    (h : q' ≤ k^2 * q) : Real.sqrt q' ≤ k * Real.sqrt q := by
  calc
    Real.sqrt q' ≤ Real.sqrt (k^2 * q) := Real.sqrt_le_sqrt h
    _ = k * Real.sqrt q := by rw [Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk]

/-- Integrating speeds along a fixed admissible curve preserves the bound. -/
theorem curve_length_bound {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (s s' : α → ℝ) (k : ℝ) (hs : Integrable s μ) (hs' : Integrable s' μ)
    (h : ∀ x, s' x ≤ k * s x) :
    (∫ x, s' x ∂μ) ≤ k * (∫ x, s x ∂μ) := by
  rw [← integral_const_mul]
  exact integral_mono hs' (hs.const_mul k) h

/-- Taking the infimum over a common nonempty family of nonnegative curve
lengths gives the corresponding distance comparison. -/
theorem path_infimum_bound {ι : Type*} [Nonempty ι] (L L' : ι → ℝ)
    (k : ℝ) (hk : 0 < k) (hn : ∀ p, 0 ≤ L' p)
    (h : ∀ p, L' p ≤ k * L p) :
    (⨅ p, L' p) ≤ k * (⨅ p, L p) := by
  have hb : BddBelow (Set.range L') := ⟨0, by rintro _ ⟨p, rfl⟩; exact hn p⟩
  have hd : (⨅ p, L' p) / k ≤ ⨅ p, L p := by
    apply le_ciInf
    intro p
    apply (div_le_iff₀ hk).mpr
    rw [mul_comm]
    exact (ciInf_le hb p).trans (h p)
  simpa only [mul_comm] using (div_le_iff₀ hk).mp hd

/-- Telescoping the logarithmic distortion budgets, without assuming a
pointwise distance-tail bound. -/
theorem cumulative_ratio (a A : ℕ → ℝ)
    (hstep : ∀ k, a k ≤ Real.exp (A (k+1)-A k)*a (k+1) ∧
      a (k+1) ≤ Real.exp (A (k+1)-A k)*a k)
    {n m : ℕ} (hnm : n ≤ m) :
    a n ≤ Real.exp (A m-A n)*a m ∧ a m ≤ Real.exp (A m-A n)*a n := by
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ m hnm ih =>
    obtain ⟨h₁, h₂⟩ := hstep m
    constructor
    · calc
        a n ≤ Real.exp (A m-A n)*a m := ih.1
        _ ≤ Real.exp (A m-A n)*(Real.exp (A (m+1)-A m)*a (m+1)) :=
          mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le
        _ = Real.exp (A (m+1)-A n)*a (m+1) := by
          rw [← mul_assoc, ← Real.exp_add]
          congr 2; ring
    · calc
        a (m+1) ≤ Real.exp (A (m+1)-A m)*a m := h₂
        _ ≤ Real.exp (A (m+1)-A m)*(Real.exp (A m-A n)*a n) :=
          mul_le_mul_of_nonneg_left ih.2 (Real.exp_pos _).le
        _ = Real.exp (A (m+1)-A n)*a n := by
          rw [← mul_assoc, ← Real.exp_add]
          congr 2; ring

/-- Summable logarithmic budgets imply a vanishing relative distortion and a
nondegenerate limit. A is the cumulative perturbation budget, T its limit.
The per-step distance comparison follows from the preceding three lemmas. -/
theorem recursive_metric_limit {X : Type*} (d : ℕ → X → X → ℝ)
    (A : ℕ → ℝ) (T : ℝ) (hA0 : A 0 = 0) (hmono : Monotone A)
    (hA : Tendsto A atTop (𝓝 T)) (hd : ∀ n, MetricKernel (d n))
    (hstep : ∀ k x y,
      d k x y ≤ Real.exp (A (k+1)-A k)*d (k+1) x y ∧
      d (k+1) x y ≤ Real.exp (A (k+1)-A k)*d k x y) :
    ∃ dlim : X → X → ℝ, MetricKernel dlim ∧
      (∀ x y, Tendsto (fun n => d n x y) atTop (𝓝 (dlim x y))) ∧
      (∀ x y, Real.exp (-T)*d 0 x y ≤ dlim x y ∧
         dlim x y ≤ Real.exp T*d 0 x y) ∧
      (∀ n x y, dist (d n x y) (dlim x y) ≤
        ((Real.exp (T-A n)-1)*Real.exp T)*d 0 x y) := by
  have hAT : ∀ n, A n ≤ T := by
    intro n
    apply ge_of_tendsto hA
    filter_upwards [eventually_ge_atTop n] with m hm
    exact hmono hm
  have hupper : ∀ n x y, d n x y ≤ Real.exp T*d 0 x y := by
    intro n x y
    have h := (cumulative_ratio (fun k => d k x y) A (fun k => hstep k x y)
      (Nat.zero_le n)).2
    rw [hA0, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hAT n)) ((hd 0).nonneg x y))
  have hlower : ∀ n x y, Real.exp (-T)*d 0 x y ≤ d n x y := by
    intro n x y
    have h := (cumulative_ratio (fun k => d k x y) A (fun k => hstep k x y)
      (Nat.zero_le n)).1
    rw [hA0, sub_zero] at h
    have h' := h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hAT n)) ((hd n).nonneg x y))
    calc
      Real.exp (-T)*d 0 x y ≤ Real.exp (-T)*(Real.exp T*d n x y) :=
        mul_le_mul_of_nonneg_left h' (Real.exp_pos _).le
      _ = d n x y := by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  let b : ℕ → ℝ := fun n => Real.exp (T-A n)-1
  have hb : ∀ n, 0 ≤ b n := by
    intro n
    dsimp [b]
    -- Explicit comparison with exp 0.
    have h' : Real.exp 0 ≤ Real.exp (T-A n) := Real.exp_le_exp.mpr (sub_nonneg.mpr (hAT n))
    rw [Real.exp_zero] at h'
    linarith
  have bzero : Tendsto b atTop (𝓝 0) := by
    have ht : Tendsto (fun n => T-A n) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => T) atTop (𝓝 T)).sub hA
    simpa [b] using ht.rexp.sub ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)))
  have hratio : ∀ n m x y, n ≤ m →
      d n x y ≤ (1+b n)*d m x y ∧ d m x y ≤ (1+b n)*d n x y := by
    intro n m x y hnm
    have h := cumulative_ratio (fun k => d k x y) A (fun k => hstep k x y) hnm
    have he : Real.exp (A m-A n) ≤ 1+b n := by
      dsimp [b]
      have h' := Real.exp_le_exp.mpr (sub_le_sub_right (hAT m) (A n))
      linarith
    exact ⟨h.1.trans (mul_le_mul_of_nonneg_right he ((hd m).nonneg x y)),
      h.2.trans (mul_le_mul_of_nonneg_right he ((hd n).nonneg x y))⟩
  have hz : Tendsto (fun n => b n * Real.exp T) atTop (𝓝 0) := by
    simpa only [zero_mul] using bzero.mul_const (Real.exp T)
  exact exists_metricKernel_of_relative_tail d (d 0) (Real.exp (-T)) (Real.exp T)
    (fun n => b n * Real.exp T) hd (hd 0) (Real.exp_pos _) hz hlower hupper
    (relative_tail_of_ratio d (d 0) (Real.exp T) b hb hupper hratio)

/-- A vanishing relative bound implies uniform convergence on every family
of pairs with a common reference-distance bound (hence bounded sets). -/
theorem uniform_on_bounded_pairs {X : Type*} (d : ℕ → X → X → ℝ)
    (dlim dref : X → X → ℝ) (b : ℕ → ℝ)
    (hb : ∀ n, 0 ≤ b n) (hz : Tendsto b atTop (𝓝 0))
    (h : ∀ n x y, dist (d n x y) (dlim x y) ≤ b n*dref x y)
    (R ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x y, dref x y ≤ R →
      dist (d n x y) (dlim x y) < ε := by
  have ht : Tendsto (fun n => b n*R) atTop (𝓝 0) := by
    simpa only [zero_mul] using hz.mul_const R
  have he : ∀ᶠ n in atTop, b n*R < ε := ht.eventually (gt_mem_nhds hε)
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  exact ⟨N, fun n hn x y hxy =>
    lt_of_le_of_lt ((h n x y).trans (mul_le_mul_of_nonneg_left hxy (hb n))) (hN n hn)⟩

/-- Uniform bi-Lipschitz equivalence preserves Hausdorff dimension of
every subset, not just the ambient space. -/
theorem hausdorff_stability {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X → Y) (K L : ℝ≥0) (hf : LipschitzWith K f)
    (ha : AntilipschitzWith L f) (s : Set X) :
    dimH (f '' s) = dimH s :=
  le_antisymm (hf.dimH_image_le s) (ha.le_dimH_image s)

/-- Exact model of singular collapse: a positive weight retains separation,
zero identifies precisely the fibers of the first projection. -/
theorem weighted_fiber_zero {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (w : ℝ) (hw : 0 < w) (p q : X × Y) :
    dist p.1 q.1 + w*dist p.2 q.2 = 0 ↔ p = q := by
  constructor
  · intro h
    have hx : dist p.1 q.1 = 0 := by
      have := mul_nonneg hw.le (dist_nonneg (x := p.2) (y := q.2))
      have := dist_nonneg (x := p.1) (y := q.1)
      linarith
    have hy : dist p.2 q.2 = 0 := by
      have hm : w*dist p.2 q.2 = 0 := by linarith
      exact (mul_eq_zero.mp hm).resolve_left (ne_of_gt hw)
    exact Prod.ext (dist_eq_zero.mp hx) (dist_eq_zero.mp hy)
  · rintro rfl
    simp

theorem weighted_fiber_limit {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (w : ℕ → ℝ) (hw : Tendsto w atTop (𝓝 0)) (p q : X × Y) :
    Tendsto (fun n => dist p.1 q.1 + w n*dist p.2 q.2) atTop
      (𝓝 (dist p.1 q.1)) := by
  simpa only [zero_mul, add_zero] using tendsto_const_nhds.add (hw.mul_const (dist p.2 q.2))

theorem collapsed_fiber_iff {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (p q : X × Y) :
    dist p.1 q.1 = 0 ↔ p.1 = q.1 := dist_eq_zero

/-- Strict Hausdorff dimension drop between a Euclidean product and its
one-dimensional quotient. The weighted metric at any positive weight
is isometric to the original after rescaling the second coordinate
when using the Euclidean norm (and bi-Lipschitz for the sum norm). -/
theorem plane_line_dimension_drop :
    dimH (Set.univ : Set (ℝ × ℝ)) = 2 ∧ dimH (Set.univ : Set ℝ) = 1 := by
  constructor
  · rw [Real.dimH_univ_eq_finrank]
    norm_num [Module.finrank_prod, Module.finrank_self]
  · exact Real.dimH_univ

/-- A two-mode heat trace: eigenvalues 0 and 1. Its logarithmic slope
-2t P'(t)/P(t) is the following spectral dimension. -/
noncomputable def twoModeDimension (t : ℝ) : ℝ :=
  2 * (t * Real.exp (-t)) / (1 + Real.exp (-t))

theorem two_mode_positive (t : ℝ) (ht : 0 < t) :
    0 < twoModeDimension t := by
  unfold twoModeDimension
  positivity

theorem two_mode_zero_scale : Tendsto twoModeDimension (𝓝 0) (𝓝 0) := by
  have h : Continuous twoModeDimension := by
    unfold twoModeDimension
    exact (continuous_const.mul (continuous_id.mul (Real.continuous_exp.comp continuous_neg))).div
      (continuous_const.add (Real.continuous_exp.comp continuous_neg)) (fun t => by positivity)
  have ht : Tendsto twoModeDimension (𝓝 0) (𝓝 (twoModeDimension 0)) := h.continuousAt
  have h0 : twoModeDimension 0 = 0 := by simp [twoModeDimension]
  rw [h0] at ht
  exact ht

theorem two_mode_long_scale : Tendsto twoModeDimension atTop (𝓝 0) := by
  have hn : Tendsto (fun t : ℝ => t * Real.exp (-t)) atTop (𝓝 0) := by
    simpa only [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hd : Tendsto (fun t : ℝ => 1 + Real.exp (-t)) atTop (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add Real.tendsto_exp_neg_atTop_nhds_zero
  have ht : Tendsto (fun t : ℝ => 2 * (t * Real.exp (-t))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hn.const_mul (2 : ℝ)
  have hh : Tendsto (fun t : ℝ => 2 * (t * Real.exp (-t)) / (1 + Real.exp (-t)))
      atTop (𝓝 ((0 : ℝ) / 1)) := ht.div hd (one_ne_zero : (1 : ℝ) ≠ 0)
  rw [zero_div] at hh
  exact hh

theorem two_mode_log_slope (t : ℝ) :
    -2*t * deriv (fun s : ℝ => 1 + Real.exp (-s)) t /
      (1 + Real.exp (-t)) = twoModeDimension t := by
  have h : HasDerivAt (fun s : ℝ => 1 + Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using ((hasDerivAt_id t).neg.exp).const_add 1
  rw [h.deriv]
  unfold twoModeDimension
  congr 1
  ring

#print axioms speed_of_quadratic_bound
#print axioms curve_length_bound
#print axioms path_infimum_bound
#print axioms cumulative_ratio
#print axioms recursive_metric_limit
#print axioms uniform_on_bounded_pairs
#print axioms hausdorff_stability
#print axioms weighted_fiber_zero
#print axioms weighted_fiber_limit
#print axioms collapsed_fiber_iff
#print axioms plane_line_dimension_drop
#print axioms two_mode_positive
#print axioms two_mode_zero_scale
#print axioms two_mode_long_scale
#print axioms two_mode_log_slope

end SpacetimeResearch
