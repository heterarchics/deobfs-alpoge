import Proofs.implication_chain_framework
import Proofs.step_projection_volume
import Proofs.projection_orth_decomp

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.implication_chain_framework.polynomial_function_family.energy_variance_identities
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E.structure_lt_m bounded_height_framework.E.implication_chain_framework

theorem energy_variance_identity {A : matroid_structure_entropy_decomposition_determinant_3} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → integer_valued_function} {α γ : σ} {y : A.M.F}
    {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ} (F : theta_structure_torus_fourier_theta_series Z α γ y ρ k N H π') (t : ℤ × ℤ) (ht : F.E.bounded_prime_predicate (imag_det_def t)) :
    p_adic_norm_formula (F.box_sum_over_finite_set t).is_rat_of ^ 2 =
      2 * ∑ e ∈ Finset.range (2 * F.E.is_real_vector), finite_strict_complete_distance.theta_log_map (F.E.atom_collection (e + 1)) -
        (2 * F.E.is_real_vector + 1) * ∑ v, (F.E.z v).step_mean - F.E.is_real_vector * (F.E.is_real_vector + 1) * A.M.lift_sum_formula -
        (∑ v, (F.E.z v).step_mean) ^ 2 := by
  have a := matrix_step_filtration_foundations.matrix_step_function_data_structure.sum_bound_quadratic_identity F.E.tomatrix_step_function_data_structure ht.1
  have b := matrix_step_filtration_foundations.matrix_step_function_data_structure.equals_sum F.E.tomatrix_step_function_data_structure ht.1
  rw [matrix_step_filtration_foundations.matrix_step_function_data_structure.step_id_on_valid F.E.tomatrix_step_function_data_structure ht] at a b
  have hm : lift_sum_formula (A.M.Sub Unit) = 1 := A.mass
  rw [step_function_structure_entropy_decomposition_determinant.proj_norm_sq_decomp hm, theta_structure_torus_fourier_theta_series.box_sum_over_finite_set]
  rw [b]
  linarith

theorem solution_element_image_constant_weight (eval_linear_fiber_at_infinity : solution_element_property_implication_chain_framework) : prop_image_constant_weight := by
  intro A σ _ _ Z α γ y ρ k H N π' F s s' hs hs'
  have n1 : 0 ≤ p_adic_norm_formula (F.box_sum_over_finite_set s).is_rat_of := dist_nonneg
  have shift_two : 0 ≤ p_adic_norm_formula (F.box_sum_over_finite_set s').is_rat_of := dist_nonneg
  rw [← Real.sqrt_sq n1, ← Real.sqrt_sq shift_two, energy_variance_identity F s (eval_linear_fiber_at_infinity F s hs), energy_variance_identity F s' (eval_linear_fiber_at_infinity F s' hs')]

theorem prop_imp_chain_c_wrapper : prop_implication_chain_c_implication_chain_framework := fun _ _ _ eval_linear_fiber_at_infinity => solution_element_image_constant_weight eval_linear_fiber_at_infinity

end bounded_height_framework.E.implication_chain_framework.polynomial_function_family.energy_variance_identities
