import Proofs.diophantine_height_bounds

open scoped BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.diophantine_approximation_main_2
open MvPolynomial

theorem Tag_map_monotone : map_commutes_with_construction_diophantine_approximation_main_9_2 := by
  intro ι s R R' _ _ σ w E U
  unfold weighted_degree_shift_diophantine_approximation_main_9
  rw [map_sum]
  simp only [map_monomial, coeff_map]
  symm
  refine Finset.sum_subset (MvPolynomial.support_map_subset σ U) ?_
  intro a _ hna
  rw [mem_support_iff, coeff_map, not_not] at hna
  rw [hna, monomial_zero]

end bounded_height_framework_2.algebraic_number_theory_minkowski.diophantine_approximation_main_2
