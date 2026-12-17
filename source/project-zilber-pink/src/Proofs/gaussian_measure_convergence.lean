module

public import Proofs.counting_function_matrix
public import Proofs.quadrant_measure_gaussian

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory Set
noncomputable section
namespace entropy_decomposition_determinant.pullback_limit_convergence

theorem gaussian_pair_continuous_at_nonzero {d : ℝ} (hd : d ≠ 0) (b : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => gaussian_tail_probability_entropy_decomposition_determinant p.1 p.2) (d, b) := by
  have ms (p : ℝ × ℝ) : MeasurableSet {z : ℝ | p.2 ≤ p.1 * z} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  refine (continuousAt_of_dominated (bound := 1) (.of_forall fun p =>
    (measurable_one.indicator (ms p)).aestronglyMeasurable)
    (.of_forall fun p => .of_forall fun z => (norm_indicator_le_norm_self _ _).trans (by simp))
    (integrable_const 1) ?_).congr (.of_forall fun p => integral_indicator_one (ms p))
  filter_upwards [Measure.ae_ne _ (b / d)] with z hz
  rcases (show d * z ≠ b by rintro rfl; simp [hd] at hz).lt_or_gt with h | h
  · exact EventuallyEq.continuousAt (y := 0) (by
      filter_upwards [(continuousAt_fst.mul continuousAt_const).eventually_lt continuousAt_snd h]
        with p hp using Set.indicator_of_notMem (not_le.2 hp) 1)
  · exact EventuallyEq.continuousAt (y := 1) (by
      filter_upwards [continuousAt_snd.eventually_lt (continuousAt_fst.mul continuousAt_const) h]
        with p hp using Set.indicator_of_mem hp.le 1)
theorem gaussian_triangular_measure_invariant_under_quadratic_relations {p q r p' q' r' : ℝ} (h₁ : p ^ 2 = p' ^ 2) (h₂ : p * q = p' * q')
    (h₃ : q ^ 2 + r ^ 2 = q' ^ 2 + r' ^ 2) : gaussian_triangular_measure p q r = gaussian_triangular_measure p' q' r' :=
  bivariate_measure_uniqueness_from_mgf (gaussian_bivariate_mgf_integrable _ _ _) (gaussian_bivariate_mgf_integrable _ _ _) fun s _ t _ => by
    rw [gaussian_bivariate_mgf_formula, gaussian_bivariate_mgf_formula]
    congr 1
    linear_combination (s ^ 2 * h₁ + 2 * s * t * h₂ + t ^ 2 * h₃) / 2
theorem sqrt_decomposition_identity_pullback_limit_convergence_3 {A B C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (h : B ^ 2 ≤ A * C) :
    √A ^ 2 = A ∧ √A * (B / √A) = B ∧ (B / √A) ^ 2 + √(C - (B / √A) ^ 2) ^ 2 = C := by
  rcases hA.eq_or_lt with rfl | pos
  · obtain rfl : B = 0 := by nlinarith
    simp [Real.sq_sqrt hC]
  have e : B ^ 2 / A ≤ C := by rwa [div_le_iff₀ pos, mul_comm]
  have := (Real.sqrt_pos.2 pos).ne'
  refine ⟨Real.sq_sqrt hA, by field_simp, ?_⟩
  rw [div_pow, Real.sq_sqrt hA, Real.sq_sqrt (sub_nonneg.2 e)]
  ring
theorem tendsto_integral_of_continuous_bounded {p q r : ℕ → ℝ} {p' q' r' : ℝ} (hp : Tendsto p atTop (𝓝 p'))
    (hq : Tendsto q atTop (𝓝 q')) (hr : Tendsto r atTop (𝓝 r')) {f : ℝ × ℝ → ℝ}
    (hf : Continuous f) (bound : ∀ z, |f z| ≤ 1) :
    Tendsto (fun k => ∫ z, f z ∂gaussian_triangular_measure (p k) (q k) (r k)) atTop
      (𝓝 (∫ z, f z ∂gaussian_triangular_measure p' q' r')) := by
  simp only [linear_transform_gaussian_integral _ _ _ hf]
  exact tendsto_integral_of_dominated_convergence 1
    (fun k => (hf.comp (by fun_prop)).aestronglyMeasurable) (integrable_const 1)
    (fun k => .of_forall fun z => bound _) (.of_forall fun z => (hf.tendsto _).comp
      ((hp.mul_const _).prodMk_nhds ((hq.mul_const _).add (hr.mul_const _))))
end entropy_decomposition_determinant.pullback_limit_convergence
