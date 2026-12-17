import Proofs.implication_chain_framework
import Proofs.stepped_point_degree_decomposition
import Proofs.orthogonal_pair_projection

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.E.implication_chain_framework.approximation_transfer_3.energy_variance_identities
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework_2.E.homogeneous_eval_membership_relation bounded_height_framework_2.E.implication_chain_framework

theorem energy_variance_identity {A : adelic_structure} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → integer_valued_function} {α γ : σ} {y : A.M.F}
    {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ} (F : theta_structure_torus_fourier_theta_series Z α γ y ρ k N H π') (t : ℤ × ℤ) (ht : F.E.exists_nonvanishing_homogeneous (int_pair_to_rat_pair t)) :
    hermitian_norm (F.ef t).shift_by_neg_mean ^ 2 =
      2 * ∑ e ∈ Finset.range (2 * F.E.is_real_vector), finite_strict_complete_distance.r_log_bound (F.E.atom_collection (e + 1)) -
        (2 * F.E.is_real_vector + 1) * ∑ v, (F.E.z v).step_mean - F.E.is_real_vector * (F.E.is_real_vector + 1) * A.M.top_val -
        (∑ v, (F.E.z v).step_mean) ^ 2 := by
  have a := matrix_step_filtration_foundations.matrix_step_function_data_structure.quadratic_sum_formula F.E.tomatrix_step_function_data_structure ht.1
  have b := matrix_step_filtration_foundations.matrix_step_function_data_structure.euclidean_sequence_length_sum F.E.tomatrix_step_function_data_structure ht.1
  rw [matrix_step_filtration_foundations.matrix_step_function_data_structure.step_identity_on_valid_points F.E.tomatrix_step_function_data_structure ht] at a b
  have hm : top_val (A.M.Sub Unit) = 1 := A.mass
  rw [step_function_structure_entropy_decomposition_determinant.proj_norm_sq_decomposition hm, theta_structure_torus_fourier_theta_series.ef]
  rw [b]
  linarith

theorem solution_element_image_constant_weight (eval_linear_fiber_at_infinity : solution_element_property_implication_chain_framework) : prop_image_constant_weight := by
  intro A σ _ _ Z α γ y ρ k H N π' F s s' hs hs'
  have n1 : 0 ≤ hermitian_norm (F.ef s).shift_by_neg_mean := dist_nonneg
  have real_combined_power_bound : 0 ≤ hermitian_norm (F.ef s').shift_by_neg_mean := dist_nonneg
  rw [← Real.sqrt_sq n1, ← Real.sqrt_sq real_combined_power_bound, energy_variance_identity F s (eval_linear_fiber_at_infinity F s hs), energy_variance_identity F s' (eval_linear_fiber_at_infinity F s' hs')]

theorem prop_imp_chain_c_wrapper : prop_implication_chain_c_implication_chain_framework := fun _ _ _ eval_linear_fiber_at_infinity => solution_element_image_constant_weight eval_linear_fiber_at_infinity

end bounded_height_framework_2.E.implication_chain_framework.approximation_transfer_3.energy_variance_identities
