import Proofs.diophantine_height_bounds_2

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_3
open MvPolynomial

theorem cell_complex_map : map_commutes_with_construction_diophantine_approximation_main_9_2 := by
  intro ι s R R' _ _ σ w E U
  unfold alpha_adjoint_commute
  rw [map_sum]
  simp only [map_monomial, coeff_map]
  symm
  refine Finset.sum_subset (MvPolynomial.support_map_subset σ U) ?_
  intro a _ hna
  rw [mem_support_iff, coeff_map, not_not] at hna
  rw [hna, monomial_zero]

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_3
