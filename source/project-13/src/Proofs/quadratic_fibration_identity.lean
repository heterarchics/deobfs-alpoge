import Proofs.implication_chain_framework
import Proofs.stepped_point_degree_decomposition
import Proofs.orthogonal_pair_projection

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.implication_chain_framework.approximation_transfer_3.energy_variance_identities
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E.homogeneous_eval_membership_relation bounded_height_framework.E.implication_chain_framework

theorem quadratic_identity_for_f {A : adelic_structure} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → integer_valued_function} {α γ : σ}
    {y : A.M.F}
    {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ} (F : fiber_data Z α γ y ρ k N H π') (t : ℤ × ℤ)
    (ht : F.E.twisted_all_steps_in_complement (int_pair_to_rat_pair t)) :
    norm_from_origin (F.ef t).shift_by_neg_mean ^ 2 =
      2 * ∑ e ∈ Finset.range (2 * F.E.total_rank_sum), finite_strict_complete_distance.log_cubed_bound (F.E.atom_collection (e + 1)) -
        (2 * F.E.total_rank_sum + 1) * ∑ v, (F.E.z v).step_mean - F.E.total_rank_sum * (F.E.total_rank_sum + 1) * A.M.top_val -
        (∑ v, (F.E.z v).step_mean) ^ 2 := by
  have a := matrix_step_filtration_foundations.matrix_step_function_data_structure.quadratic_sum_formula F.E.tomatrix_step_function_data_structure ht.1
  have b := matrix_step_filtration_foundations.matrix_step_function_data_structure.euclidean_sequence_length_sum F.E.tomatrix_step_function_data_structure ht.1
  rw [matrix_step_filtration_foundations.matrix_step_function_data_structure.step_identity_on_valid_points F.E.tomatrix_step_function_data_structure ht] at a b
  have hm : top_val (A.M.Sub Unit) = 1 := A.mass
  rw [step_function_structure_entropy_decomposition_determinant.proj_norm_sq_decomposition hm, fiber_data.ef]
  rw [b]
  linarith

theorem fibration_constant_first_component_from_ell_condition (eval_linear_fiber_at_infinity : fibration_pair_ell_condition) : fibration_constant_first_component := by
  intro A σ _ _ Z α γ y ρ k H N π' F s s' hs hs'
  have n1 : 0 ≤ norm_from_origin (F.ef s).shift_by_neg_mean := dist_nonneg
  have shift_two : 0 ≤ norm_from_origin (F.ef s').shift_by_neg_mean := dist_nonneg
  rw [← Real.sqrt_sq n1, ← Real.sqrt_sq shift_two, quadratic_identity_for_f F s (eval_linear_fiber_at_infinity F s hs),
      quadratic_identity_for_f F s' (eval_linear_fiber_at_infinity F s' hs')]

theorem prop_imp_chain_c_wrapper : prop_implication_chain_c_implication_chain_framework := fun _ _ _ eval_linear_fiber_at_infinity => fibration_constant_first_component_from_ell_condition eval_linear_fiber_at_infinity

end bounded_height_framework.E.implication_chain_framework.approximation_transfer_3.energy_variance_identities
