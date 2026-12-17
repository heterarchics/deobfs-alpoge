module
public import Proofs.counting_function_matrix
import Proofs.measure_call_option_identity
import Proofs.gaussian_chernoff_bound

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory Set
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.gaussian_integral_characterization
open normed_smul_metric_space

private theorem product_gamma_integrable (d : ℝ) : Integrable (fun z => d * z) (gaussianReal 0 1) :=
  ((memLp_id_gaussianReal 1).integrable (by norm_num)).const_mul d

private theorem hinge_loss_gaussian_integral (d ϑ : ℝ) : ∫ z, max (-(d * z) - ϑ) 0 ∂gaussianReal 0 1 = gaussian_truncated_expectation d ϑ := by
  have h := integral_map (μ := gaussianReal 0 1) (φ := (-·)) (f := fun z => max (d * z - ϑ) 0)
    (by fun_prop) (by fun_prop)
  simp_all [gaussian_truncated_expectation, gaussianReal_map_neg]

theorem integrated_hinge_loss_equals_d_squared (d : ℝ) :
    2 * ∫ ϑ in Ioi (0 : ℝ), (gaussian_truncated_expectation d ϑ + gaussian_truncated_expectation d ϑ) = d ^ 2 := by
  have cut := call_option_measure_moments.integrable_sign_function (product_gamma_integrable d)
  have one : IntegrableOn (gaussian_truncated_expectation d) (Ioi 0) := antitone_nonneg_dominated_is_integrable
    (fun a b hab => integral_mono (cut b) (cut a) fun z => by dsimp; gcongr)
    (tail_bound_nonneg d) fun _ => le_rfl
  have key := call_option_measure_moments.gaussian_variance_integral (μ := gaussianReal 0 1) (X := (d * ·)) (by fun_prop)
    (product_gamma_integrable d) (by simp only [hinge_loss_gaussian_integral]; exact one.add one)
  have double_poly_map : ∫ z, z ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_id_gaussianReal] using
      (variance_of_integral_eq_zero (μ := gaussianReal 0 1) aemeasurable_id integral_id_gaussianReal).symm
  simp only [hinge_loss_gaussian_integral, mul_pow, integral_const_mul, double_poly_map, mul_one] at key
  exact key.2.symm

variable {L : Type*} [valued_complete_lattice L]

theorem difference_integral_reduction (y : step_function_structure_entropy_decomposition_determinant L) (ϑ : ℝ) :
    ∫ p, max (p.1 - p.2 - ϑ) 0 ∂step_function_structure_entropy_decomposition_determinant.joint_step_measure y 0 = ∫ a, max (a - ϑ) 0 ∂y.measure_m_equals_opaque_constant := by
  have e : step_function_structure_entropy_decomposition_determinant.joint_step_measure y 0 = y.measure_m_equals_opaque_constant.map fun a => (a, 0) := step_function_structure_entropy_decomposition_determinant.joint_measure_uniqueness _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]
    split_ifs with hb <;> simp [hb, ← step_function_structure_entropy_decomposition_determinant.real_icI_eq_val_step, valued_complete_lattice.val_bot, preimage, Ici_def]
  rw [e, integral_map (by fun_prop) (by fun_prop)]
  simp

theorem gaussian_call_integral_characterizes_scaled_gaussian {y : step_function_structure_entropy_decomposition_determinant L} {d : ℝ} (h : ∀ ϑ, ∫ a, max (a - ϑ) 0 ∂y.measure_m_equals_opaque_constant = gaussian_truncated_expectation d ϑ) :
    y.measure_m_equals_opaque_constant = (gaussianReal 0 1).map fun z => d * z := by
  have int : Integrable (fun a => a) y.measure_m_equals_opaque_constant := step_function_structure_entropy_decomposition_determinant.joint_measure_fst_marginal_eq y y ▸
    (integrable_map_measure (by fun_prop) (by fun_prop)).2 (step_function_structure_entropy_decomposition_determinant.pair_fst_integrable y y)
  refine call_option_measure_moments.measure_determined_by_call_prices int
    ((integrable_map_measure (by fun_prop) (by fun_prop)).2 (product_gamma_integrable d)) fun r => ?_
  rw [h, integral_map (by fun_prop) (by fun_prop), gaussian_truncated_expectation]

theorem gaussian_scaled_real_cdf_upper (d b : ℝ) : ((gaussianReal 0 1).map fun z => d * z).real (Ici b) = gaussian_tail_probability_entropy_decomposition_determinant d b :=
  map_measureReal_apply (by fun_prop) measurableSet_Ici

theorem scaled_gaussian_singleton_measure_zero {d : ℝ} (hd : d ≠ 0) (b : ℝ) : ((gaussianReal 0 1).map fun z => d * z) {b} = 0 := by
  rw [gaussianReal_map_const_mul]
  exact gaussianReal_absolutelyContinuous _ (by simp [← NNReal.coe_ne_zero, hd]) Real.volume_singleton

theorem norm_scalar_multiple_from_norm_and_distance {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {x y : X} {ξ : ℝ≥0}
    (hn : p_adic_norm_formula y = ξ * p_adic_norm_formula x) (hd : dist y x = |(ξ : ℝ) - 1| * p_adic_norm_formula x) : y = ξ • x := by
  have h := inner_smul_right_normed_cone_structure ξ y x
  simp only [fin_sum_inclusion, norm_smul_nnreal, hn, hd, mul_pow, sq_abs] at h
  exact dist_eq_zero.1 (sq_eq_zero_iff.1 (by linear_combination -2 * h))

end entropy_decomposition_determinant.gaussian_integral_characterization
