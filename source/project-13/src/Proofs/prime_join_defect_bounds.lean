import Proofs.box_convolution_condition

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility
open entropy_decomposition_determinant NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace prime_defect_nonnegativity

private theorem log_prime_weight_nonneg (A : masking_structure) (ℓ : Nat.Primes) (U U' : A.M.Sub Unit) :
    0 ≤ Real.log ℓ * A.B.sup_relation_real ℓ U U' :=
  mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

private theorem b_invariant_nonneg (A : masking_structure) (U U' : A.M.Sub Unit) : 0 ≤ A.B.ultrafilter_weighted_prime_log_sum U U' :=
  tsum_nonneg fun ℓ => log_prime_weight_nonneg A ℓ U U'

end prime_defect_nonnegativity

open prime_defect_nonnegativity in
theorem box_implies_arithmetic_bound (parts : Box.box_condition_box_convolution_bounds) : prime_defect_nonnegativity := by
  obtain ⟨total_coeff_degree, hsum, h_main_bound_2⟩ := parts
  intro A U U' hU hU'
  have hsup := total_coeff_degree A U U' hU hU'
  have hs := A.nonpositive_on (A.vanishing_sup hU hU')
  have hi := A.nonpositive_on (A.vanishing_inter hU hU')
  have fiber_card_bound_2 := b_invariant_nonneg A U U'
  refine ⟨⟨fun ℓ => ENNReal.toReal_nonneg, fun s => ?_⟩, by linarith, by linarith, h_main_bound_2 A U U' hU hU'⟩
  have hle : ∑ ℓ ∈ s, Real.log ℓ * A.B.sup_relation_real ℓ U U' ≤ A.B.ultrafilter_weighted_prime_log_sum U U' :=
    (hsum A U U' hU hU').sum_le_tsum s fun ℓ _ => log_prime_weight_nonneg A ℓ U U'
  have heq : ∑ ℓ ∈ s, A.B.sup_relation_real ℓ U U' * Real.log (ℓ : ℕ) = ∑ ℓ ∈ s, Real.log ℓ * A.B.sup_relation_real ℓ U U' :=
    Finset.sum_congr rfl fun ℓ _ => mul_comm _ _
  rw [heq]
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility
