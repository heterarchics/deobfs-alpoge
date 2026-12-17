import Proofs.witt_vector_frobenius_product
import Proofs.lifting_approximation_conditions

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.evaluation_continuity_factorization.witt_vector_frobenius_product
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.algebraic_number_theory_minkowski

def p_adic_linear_independence_prop : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ), witt_vector_multiplicative_function p c → ∃ π : ∀ N : ℝ, main_hypotheses_bundle_automorphic_transfer_framework_2 (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) dep →ₗ[entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p] filtration_dual p dep (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) N,
    lifting_structure_graded_ideal_witt_constructions p dep (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) π (product_expansion_from_integer_weights p dep c (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p)) ∧
      ∀ y : ι → witt_vector_over_Zp p, lifting_coefficient_condition π (witt_product_over_depth dep c (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) y) y

end bounded_height_framework.algebraic_number_theory_minkowski.evaluation_continuity_factorization.witt_vector_frobenius_product
