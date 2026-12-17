import Proofs.hilbert_nullstellensatz_core

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)

def monotone_bounded_growth_condition : Prop := (∀ l l' M M', l ≤ l' → M ≤ M' → recursive_bound l M ≤ recursive_bound l' M') ∧
  ∀ l M, recursive_bound l M ≤ (8 * M + 8) ^ (3 ^ l)

end bounded_height_framework.hilbert_nullstellensatz_core
