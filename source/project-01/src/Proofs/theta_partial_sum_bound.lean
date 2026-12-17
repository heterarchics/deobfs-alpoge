import Proofs.local_height_subadditivity_2

open scoped BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.entropy_admissibility.strict_complete_distance
open entropy_decomposition_determinant NumberField bounded_height_framework_2.algebraic_number_theory_minkowski bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms bounded_height_framework_2.algebraic_number_theory_minkowski.entropy_admissibility

theorem main_theta_partial_sum_bound (h : summable_log_times_b) : partial_sum_bound_local_height_subadditivity := by
  intro A q U U' s hU hU' hq
  have hsum := (h A U U' hU hU').2
  have hle : ∑ ℓ ∈ insert q s, Real.log ℓ * A.B.prime_join_defect ℓ U U' ≤
      ∑' ℓ : Nat.Primes, Real.log ℓ * A.B.prime_join_defect ℓ U U' :=
    hsum.sum_le_tsum _ fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  rw [Finset.sum_insert hq] at hle
  unfold structure_tate_data.prime_excluded_weighted_sum_group_action_invariance structure_tate_data.ultrafilter_weighted_prime_log_sum
  linarith

end bounded_height_framework_2.algebraic_number_theory_minkowski.entropy_admissibility.strict_complete_distance
