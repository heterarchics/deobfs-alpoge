import Mathlib
import Proofs.transcendence_approximation
import Proofs.bivariate_approximation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace transcendence_approximation_main

theorem structural_property_instance_transcendence_approximation_main : pairwise_relation_polynomial := by
  obtain ⟨κ, -, h⟩ := transcendence_degree_and_diophantine_approximation.polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.divisibility_integral_coefficient
  intro N hN
  obtain ⟨a, d, D, -, -, -, -, h5⟩ := h N hN
  refine ⟨∑ p ∈ Finset.range (N ^ 4 + 1) ×ˢ Finset.range (N ^ 4 + 1),
    MvPolynomial.monomial (Finsupp.single 0 p.2 + Finsupp.single 1 p.1) (a p : ℚ), ?_, fun x y => ?_⟩
  · refine MvPolynomial.totalDegree_finsetSum_le fun p hp =>
      (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finset.mem_product, Finset.mem_range] at hp
    have pair_three_eq_mul : p.2 + p.1 ≤ 2 * N ^ 4 := by omega
    simpa [Fin.sum_univ_two] using pair_three_eq_mul
  · rw [← h5, map_sum]
    refine Eq.congr_left (Finset.sum_congr rfl fun p _ => ?_)
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
    simp [Fin.prod_univ_two, mul_assoc]

end transcendence_approximation_main
