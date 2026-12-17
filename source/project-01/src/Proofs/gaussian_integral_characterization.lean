module

public import Proofs.counting_function_gaussian
import Proofs.measure_call_determination
import Proofs.gaussian_tail_bound

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory Set
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.gaussian_integral_characterization
open normed_smul_metric_space

private theorem linear_gaussian_integrable (d : ℝ) : Integrable (fun z => d * z) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal 1).integrable le_rfl |>.const_mul d

private theorem gaussian_max_integral_formula (d ϑ : ℝ) : ∫ z, max (-(d * z) - ϑ) 0 ∂gaussianReal 0 1 = gaussian_truncated_expectation d ϑ := by
  have sym : (gaussianReal 0 1).map (fun z : ℝ => -z) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  rw [gaussian_truncated_expectation, ← sym, integral_map (by fun_prop) (by fun_prop), sym]
  simp only [mul_neg, neg_neg]

theorem double_integral_equals_d_squared (d : ℝ) :
    2 * ∫ ϑ in Ioi (0 : ℝ), (gaussian_truncated_expectation d ϑ + gaussian_truncated_expectation d ϑ) = d ^ 2 := by
  have anti : Antitone (gaussian_truncated_expectation d) := fun ϑ threshold_val h =>
    integral_mono (call_option_measure_moments.integrable_prod_x (linear_gaussian_integrable d) _) (call_option_measure_moments.integrable_prod_x (linear_gaussian_integrable d) _)
      fun z => max_le_max_right 0 (sub_le_sub_left h _)
  have int := integrable_on_positive_reals_by_domination anti (tail_bound_nonneg d) fun _ => le_rfl
  have second : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_eq_integral measurable_id'.aemeasurable] using variance_fun_id_gaussianReal (μ := 0) (v := 1)
  have sq := (call_option_measure_moments.X_squared_integral_equals_v (by fun_prop) (linear_gaussian_integrable d)
    (by simp only [gaussian_max_integral_formula]; exact int.add int)).2
  simp only [gaussian_max_integral_formula, mul_pow, integral_const_mul, second, mul_one] at sq
  exact sq.symm

variable {L : Type*} [valued_complete_lattice L]

theorem pair_difference_integral_reduction (y : step_function_structure_entropy_decomposition_determinant L) (ϑ : ℝ) :
    ∫ p, max (p.1 - p.2 - ϑ) 0 ∂step_function_structure_entropy_decomposition_determinant.joint_step_measure y 0 = ∫ a, max (a - ϑ) 0 ∂y.ad_equiv_t_scalar_action := by
  have e := step_function_structure_entropy_decomposition_determinant.scaled_product_measure 1 0 y y
  rw [step_function_structure_entropy_decomposition_determinant.scalar_one_action_id, step_function_structure_entropy_decomposition_determinant.scalar_zero_is_constant_zero, ← step_function_structure_entropy_decomposition_determinant.zero_eq_pair_zero_zero] at e
  rw [e, step_function_structure_entropy_decomposition_determinant.ad_equiv_t_scalar_action, integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  simp

theorem gaussian_characterization_by_put_option {y : step_function_structure_entropy_decomposition_determinant L} {d : ℝ} (h : ∀ ϑ, ∫ a, max (a - ϑ) 0 ∂y.ad_equiv_t_scalar_action = gaussian_truncated_expectation d ϑ) :
    y.ad_equiv_t_scalar_action = (gaussianReal 0 1).map fun z => d * z := by
  refine call_option_measure_moments.measure_determined_by_call_function ((step_function_structure_entropy_decomposition_determinant.identity_memLp2 y).integrable one_le_two)
    ((integrable_map_measure (by fun_prop) (by fun_prop)).2 (linear_gaussian_integrable d)) fun ϑ => ?_
  rw [h, integral_map (by fun_prop) (by fun_prop), gaussian_truncated_expectation]

theorem gaussian_scaled_real_cdf_upper (d b : ℝ) : ((gaussianReal 0 1).map fun z => d * z).real (Ici b) = gaussian_tail_probability_entropy_decomposition_determinant d b :=
  map_measureReal_apply (by fun_prop) measurableSet_Ici

theorem gaussian_scaled_singleton_measure_zero {d : ℝ} (hd : d ≠ 0) (b : ℝ) : ((gaussianReal 0 1).map fun z => d * z) {b} = 0 := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton b)]
  exact Set.Subsingleton.measure_zero (Set.subsingleton_singleton.preimage (mul_right_injective₀ hd)) _

theorem norm_eq_scalar_mul_implies_proportional {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {x y : X} {ξ : ℝ≥0}
    (hn : hermitian_norm y = ξ * hermitian_norm x) (hd : dist y x = |(ξ : ℝ) - 1| * hermitian_norm x) : y = ξ • x := by
  have prod := dist_sq_formula_geodesic_square_embedding y x
  have sq := dist_sq_formula_geodesic_square_embedding y (ξ • x)
  rw [hd, mul_pow, sq_abs, hn] at prod
  rw [bregman_smul_right, gauss_valuation_smul, hn] at sq
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination sq - ξ * prod))

end entropy_decomposition_determinant.gaussian_integral_characterization
