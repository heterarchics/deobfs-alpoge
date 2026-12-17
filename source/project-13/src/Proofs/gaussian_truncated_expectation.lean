module

public import Proofs.counting_function_gaussian
public import Proofs.gaussian_tail_bound
import Proofs.interval_indicator_integrability

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory Set
noncomputable section
namespace entropy_decomposition_determinant

private theorem linear_gaussian_integrable (d : ℝ) : Integrable (fun z => d * z) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal 1).integrable le_rfl |>.const_mul d

private theorem relu_integrable_gaussian (d ϑ : ℝ) : Integrable (fun z => max (d * z - ϑ) 0) (gaussianReal 0 1) :=
  ((linear_gaussian_integrable d).sub (integrable_const ϑ)).sup (integrable_const 0)

theorem homogeneity_of_opaque_function {d : ℝ} (hd : 0 ≤ d) (ϑ : ℝ) : gaussian_truncated_expectation d (d * ϑ) = d * gaussian_truncated_expectation 1 ϑ := by
  simp only [gaussian_truncated_expectation, ← integral_const_mul, mul_max_of_nonneg _ _ hd, one_mul, mul_sub, mul_zero]

theorem integral_scaling_quadratic {d : ℝ} (hd : 0 ≤ d) :
    ∫ r in Ioi (0 : ℝ), gaussian_truncated_expectation d r = d ^ 2 * ∫ r in Ioi (0 : ℝ), gaussian_truncated_expectation 1 r := by
  rcases hd.eq_or_lt with rfl | hd
  · rw [setIntegral_eq_zero_of_forall_eq_zero fun r hr => by simp [gaussian_truncated_expectation, le_of_lt hr]]
    simp
  · have := integral_comp_mul_left_Ioi (gaussian_truncated_expectation d) 0 hd
    simp only [homogeneity_of_opaque_function hd.le, integral_const_mul, mul_zero, smul_eq_mul] at this
    rw [sq, mul_assoc, this, mul_inv_cancel_left₀ hd.ne']

theorem limit_difference (d β : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    Tendsto (fun ξ => gaussian_truncated_expectation (ξ * d) (ξ * β - φ) - gaussian_truncated_expectation (ξ * d) (ξ * β)) atTop
      (𝓝 (φ * gaussian_tail_probability_entropy_decomposition_determinant d β)) := by
  have hm : MeasurableSet {z : ℝ | β ≤ d * z} := measurableSet_le measurable_const (by fun_prop)
  simp only [gaussian_truncated_expectation, ← integral_sub (relu_integrable_gaussian _ _) (relu_integrable_gaussian _ _)]
  rw [gaussian_tail_probability_entropy_decomposition_determinant, mul_comm φ, ← smul_eq_mul, ← integral_indicator_const φ hm]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => φ) (.of_forall fun ξ => ?_)
    (.of_forall fun ξ => .of_forall fun z => ?_) (integrable_const φ) (.of_forall fun z => ?_)
  · exact ((relu_integrable_gaussian _ _).sub (relu_integrable_gaussian _ _)).aestronglyMeasurable
  · refine (abs_max_sub_max_le_abs _ _ _).trans_eq ?_
    rw [show ξ * d * z - (ξ * β - φ) - (ξ * d * z - ξ * β) = φ by ring, abs_of_nonneg hφ]
  · refine tendsto_const_nhds.congr' ?_
    by_cases h : β ≤ d * z
    · filter_upwards [eventually_ge_atTop 0] with ξ hξ
      have := mul_le_mul_of_nonneg_left h hξ
      rw [indicator_of_mem (show z ∈ {z | β ≤ d * z} from h), max_eq_left (by linarith), max_eq_left (by linarith)]
      ring
    · filter_upwards [(tendsto_id.atTop_mul_const (sub_pos.2 (not_le.1 h))).eventually_ge_atTop φ] with ξ hξ
      rw [id] at hξ
      rw [indicator_of_notMem (show z ∉ {z | β ≤ d * z} from h), max_eq_right (by linarith),
        max_eq_right (by linarith), sub_self]

theorem at_zero_entropy_decomposition_determinant_2 (β : ℝ) : gaussian_tail_probability_entropy_decomposition_determinant 0 β = if β ≤ 0 then 1 else 0 := by
  split_ifs with h <;> simp [gaussian_tail_probability_entropy_decomposition_determinant, h]

theorem minus_step_integrable (d : ℝ) : Integrable fun b => gaussian_tail_probability_entropy_decomposition_determinant d b - if b < 0 then (1 : ℝ) else 0 :=
  integrable_superlevel_set_measure (by fun_prop) (linear_gaussian_integrable d)

theorem integral_shifted_step_function_zero (d : ℝ) : ∫ b, (gaussian_tail_probability_entropy_decomposition_determinant d b - if b < 0 then (1 : ℝ) else 0) = 0 := by
  refine (integral_superlevel_set_eq_integral_X (by fun_prop) (linear_gaussian_integrable d)).trans ?_
  rw [integral_const_mul, integral_id_gaussianReal, mul_zero]

end entropy_decomposition_determinant
