module
public import Proofs.diophantine_approx_main

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.approximation_teichmuller.composite_hypothesis_structure_bivariate_transcendence_valuation
open NumberField

theorem norm_product_nonzero_coeff_mod_p_instance : norm_product_nonzero_coeff_mod_p := by
  intro F _ _ d p _ σ x H_product_rule hx i
  have hN : ((Algebra.norm ℤ x : ℤ) : entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ≠ 0 := by
    rwa [Ne, CharP.intCast_eq_zero_iff (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p]
  have hc : WittVector.constantCoeff (∏ j, σ j x) ≠ 0 := by
    rw [H_product_rule x, map_intCast]
    exact hN
  rw [map_prod, Finset.prod_ne_zero_iff] at hc
  simpa [WittVector.constantCoeff_apply] using hc i (Finset.mem_univ i)

end bounded_height_framework.diophantine_approximation_bounds.approximation_teichmuller.composite_hypothesis_structure_bivariate_transcendence_valuation
