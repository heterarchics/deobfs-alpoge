import Proofs.witt_vector_frobenius_4

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (positive_valuation_set)

def witt_vector_teichmuller_approximation : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (x : witt_vector_over_Zp p), ∃ t : ℕ → positive_valuation_set p,
  (p : witt_vector_over_Zp p) ^ n ∣ x - ∑ c ∈ Finset.range n, (p : witt_vector_over_Zp p) ^ c * WittVector.teichmuller p (t c)

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
