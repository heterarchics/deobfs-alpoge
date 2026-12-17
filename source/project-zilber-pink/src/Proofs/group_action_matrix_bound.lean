import Proofs.padic_height_step_bounds
import Proofs.entropy_degree_bounds
import Proofs.permutation_matrix_submodule_eval
import Proofs.translated_distance_bounds

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.global_zeta_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 normed_smul_metric_space

theorem prime_log_sum_nonneg {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) (q : Nat.Primes) {S T : A.M.Sub Unit} (hS : A.sub_module_closure_inductive S)
    (hT : A.sub_module_closure_inductive T) : 0 ≤ prime_excluded_weighted_sum_group_action_invariance A q S T := by
  have h : Real.log q * A.prime_join_defect q S T ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.prime_join_defect ℓ S T := by
    have h' := (translated_relation_scaled_measure.prime_log_weighted_summable d hS hT).sum_le_tsum {q} fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    rw [Finset.sum_singleton] at h'
    exact h'
  unfold prime_excluded_weighted_sum_group_action_invariance relation_path_of_length.full_log_weighted_sum
  linarith

theorem matrix_entry_bound_by_determinant_group_action_invariance : diophantine_approximation_and_covering := by
  intro A d q n S T hS hT
  refine ⟨prime_log_sum_nonneg d q hS hT, ?_⟩
  have total_coeff_degree := d.sup_subspace_bound hS hT
  have hb := matroid_structure_entropy_decomposition_determinant_3.eval_submodular_inequality_submodule_elimination_and_entropy q d hS hT n
  have nonvanishing_log_representation : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have hb' := mul_le_mul_of_nonneg_left hb nonvanishing_log_representation
  simp only [Fintype.card_unit, Nat.cast_one] at total_coeff_degree
  unfold epsilon_lift prime_excluded_weighted_sum_group_action_invariance relation_path_of_length.full_log_weighted_sum
  linarith [hb', total_coeff_degree]

end bounded_height_framework.E.global_zeta_properties
