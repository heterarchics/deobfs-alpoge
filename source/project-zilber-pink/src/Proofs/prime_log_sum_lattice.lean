import Proofs.submodular_summability_bounds

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace prime_log_sum_nonneg_2

theorem prime_log_sum_nonneg (A : masking_structure) (q : Nat.Primes) {S T : A.M.Sub Unit}
    (h : Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.prime_join_defect ℓ S T) : 0 ≤ A.B.prime_excluded_weighted_sum_group_action_invariance q S T := by
  have h' : Real.log q * A.B.prime_join_defect q S T ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.B.prime_join_defect ℓ S T := by
    have h'' := h.sum_le_tsum {q} fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    rwa [Finset.sum_singleton] at h''
  unfold structure_tate_data.prime_excluded_weighted_sum_group_action_invariance structure_tate_data.exists_isometry_embedding_qbar_to_C
  linarith

end prime_log_sum_nonneg_2

theorem main_result_under_conditions (deg : matrix_valuation_lattice_height.submodular_like_inequality) (summable : matrix_valuation_lattice_height.summable_log_times_b)
    (submodular_ineq_b : matrix_valuation_lattice_height.submodular_inequality_b) : lattice_parallelogram_inequality := by
  intro A q n S T hS hT
  refine ⟨prime_log_sum_nonneg_2.prime_log_sum_nonneg A q (summable A S T hS hT), ?_⟩
  have total_coeff_degree := deg A S T hS hT
  have hb := mul_le_mul_of_nonneg_left (submodular_ineq_b A q S T n hS hT) (Real.log_natCast_nonneg (q : ℕ))
  unfold masking_structure.epsilon_lift structure_tate_data.prime_excluded_weighted_sum_group_action_invariance
  linarith [hb, total_coeff_degree]

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility
