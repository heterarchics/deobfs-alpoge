module
public import Proofs.counting_function_matrix
public import Proofs.gaussian_chernoff_bound
import Proofs.signed_indicator_integral

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory Set
noncomputable section
namespace entropy_decomposition_determinant

private theorem product_gamma_integrable (d : ℝ) : Integrable (fun z => d * z) (gaussianReal 0 1) :=
  ((memLp_id_gaussianReal 1).integrable (by simp)).const_mul d

private theorem integrable_max_sub_r (d ϑ : ℝ) : Integrable (fun z => max (d * z - ϑ) 0) (gaussianReal 0 1) :=
  ((product_gamma_integrable d).sub (integrable_const ϑ)).pos_part

theorem homogeneity_of_opaque_function {d : ℝ} (hd : 0 ≤ d) (ϑ : ℝ) : gaussian_truncated_expectation d (d * ϑ) = d * gaussian_truncated_expectation 1 ϑ := by
  simp only [gaussian_truncated_expectation, ← integral_const_mul, mul_max_of_nonneg _ _ hd, mul_zero, mul_sub,
    one_mul]

theorem expected_positive_part_integral_scaling {d : ℝ} (hd : 0 ≤ d) :
    ∫ r in Ioi (0 : ℝ), gaussian_truncated_expectation d r = d ^ 2 * ∫ r in Ioi (0 : ℝ), gaussian_truncated_expectation 1 r := by
  rcases hd.eq_or_lt with rfl | hd
  · rw [zero_pow two_ne_zero, zero_mul]
    refine (setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_).trans (integral_zero ℝ ℝ)
    simp [gaussian_truncated_expectation, (mem_Ioi.1 hr).le]
  · have h := congrArg (d * ·) (integral_comp_mul_left_Ioi (gaussian_truncated_expectation d) 0 hd)
    simp only [mul_zero, homogeneity_of_opaque_function hd.le, integral_const_mul, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hd.ne', one_mul] at h
    rw [← h]
    ring

theorem asymptotic_difference_limit (d β : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    Tendsto (fun ξ => gaussian_truncated_expectation (ξ * d) (ξ * β - φ) - gaussian_truncated_expectation (ξ * d) (ξ * β)) atTop
      (𝓝 (φ * gaussian_tail_probability_entropy_decomposition_determinant d β)) := by
  have hs : MeasurableSet {z : ℝ | β ≤ d * z} :=
    measurableSet_le measurable_const (measurable_id.const_mul d)
  rw [show φ * gaussian_tail_probability_entropy_decomposition_determinant d β = ∫ z, {z | β ≤ d * z}.indicator (fun _ => φ) z ∂gaussianReal 0 1 by
    rw [integral_indicator_const _ hs, smul_eq_mul, mul_comm]; rfl]
  refine (tendsto_integral_filter_of_dominated_convergence
    (F := fun ξ z => max (ξ * d * z - (ξ * β - φ)) 0 - max (ξ * d * z - ξ * β) 0) (fun _ => φ)
    (.of_forall fun ξ => ((integrable_max_sub_r _ _).sub (integrable_max_sub_r _ _)).aestronglyMeasurable)
    (.of_forall fun ξ => .of_forall fun z => ?_) (integrable_const φ)
    (.of_forall fun z => ?_)).congr fun ξ => ?_
  · have := abs_max_sub_max_le_abs (ξ * d * z - (ξ * β - φ)) (ξ * d * z - ξ * β) 0
    rwa [sub_sub_sub_cancel_left, sub_sub_cancel, abs_of_nonneg hφ, ← Real.norm_eq_abs] at this
  · by_cases h : β ≤ d * z
    · rw [indicator_of_mem (show z ∈ {z | β ≤ d * z} from h)]
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun ξ hξ => ?_)
      have : 0 ≤ ξ * (d * z - β) := mul_nonneg hξ (sub_nonneg.2 h)
      dsimp only
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      ring
    · rw [indicator_of_notMem (show z ∉ {z | β ≤ d * z} from h)]
      have hu : 0 < β - d * z := by linarith [not_le.1 h]
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop (φ / (β - d * z))).mono fun ξ hξ => ?_)
      have h₁ : φ ≤ ξ * (β - d * z) := (div_le_iff₀ hu).1 hξ
      dsimp only
      rw [max_eq_right (by linarith), max_eq_right (by linarith), sub_zero]
  · simp only [gaussian_truncated_expectation]
    exact integral_sub (integrable_max_sub_r _ _) (integrable_max_sub_r _ _)

theorem at_zero_entropy_decomposition_determinant_3 (β : ℝ) : gaussian_tail_probability_entropy_decomposition_determinant 0 β = if β ≤ 0 then 1 else 0 := by
  by_cases h : β ≤ 0 <;> simp [gaussian_tail_probability_entropy_decomposition_determinant, h]

theorem minus_indicator_integrable (d : ℝ) : Integrable fun b => gaussian_tail_probability_entropy_decomposition_determinant d b - if b < 0 then (1 : ℝ) else 0 :=
  integrable_cdf_complement (X := fun z => d * z) (measurable_id.const_mul d) (product_gamma_integrable d)

theorem integral_of_minus_step_is_zero (d : ℝ) : ∫ b, (gaussian_tail_probability_entropy_decomposition_determinant d b - if b < 0 then (1 : ℝ) else 0) = 0 := by
  refine (integral_cdf_complement_eq_expectation (X := fun z => d * z) (measurable_id.const_mul d)
    (product_gamma_integrable d)).trans ?_
  rw [integral_const_mul, integral_id_gaussianReal, mul_zero]

end entropy_decomposition_determinant
