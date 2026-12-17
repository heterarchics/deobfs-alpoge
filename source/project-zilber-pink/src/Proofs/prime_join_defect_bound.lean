import Proofs.box_convolution_bounds_3

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility
open entropy_decomposition_determinant NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace subgroup_join_meet_bounds

private theorem log_prime_times_bounded_nonneg (A : masking_structure) (ℓ : Nat.Primes) (U U' : A.M.Sub Unit) :
    0 ≤ Real.log ℓ * A.B.prime_join_defect ℓ U U' :=
  mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

private theorem limit_value_nonneg (A : masking_structure) (U U' : A.M.Sub Unit) : 0 ≤ A.B.exists_isometry_embedding_qbar_to_C U U' :=
  tsum_nonneg fun ℓ => log_prime_times_bounded_nonneg A ℓ U U'

end subgroup_join_meet_bounds

open subgroup_join_meet_bounds in
theorem box_implies_arithmetic_bound (parts : Box.box_condition_box_convolution_bounds) : subgroup_join_meet_bounds := by
  obtain ⟨total_coeff_degree, hsum, h_main_bound_2⟩ := parts
  intro A U U' hU hU'
  have hsup := total_coeff_degree A U U' hU hU'
  have hs := A.nonpositive_on (A.is_unit_submodule_sup hU hU')
  have hi := A.nonpositive_on (A.good_closed_under_meet hU hU')
  have fiber_card_bound := limit_value_nonneg A U U'
  refine ⟨⟨fun ℓ => ENNReal.toReal_nonneg, fun s => ?_⟩, by linarith, by linarith, h_main_bound_2 A U U' hU hU'⟩
  have hle : ∑ ℓ ∈ s, Real.log ℓ * A.B.prime_join_defect ℓ U U' ≤ A.B.exists_isometry_embedding_qbar_to_C U U' :=
    (hsum A U U' hU hU').sum_le_tsum s fun ℓ _ => log_prime_times_bounded_nonneg A ℓ U U'
  have heq : ∑ ℓ ∈ s, A.B.prime_join_defect ℓ U U' * Real.log (ℓ : ℕ) = ∑ ℓ ∈ s, Real.log ℓ * A.B.prime_join_defect ℓ U U' :=
    Finset.sum_congr rfl fun ℓ _ => mul_comm _ _
  rw [heq]
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility
