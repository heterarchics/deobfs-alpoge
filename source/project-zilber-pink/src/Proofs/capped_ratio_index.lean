module
public import Proofs.sieve_truncated_sequence

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

def capped_ratio (t μ : ℝ) : ℝ := min 1 (max μ 0 / t)

def uncapped_ratio (lam μ : ℝ) : ℝ := max μ 0 / lam

def adjusted_difference (t lam μ : ℝ) : ℝ := 2 * capped_ratio t μ - 1 - 2 * uncapped_ratio lam μ

def weighted_index_function_def (H N' : ℕ) : saturation_set → ℤ := fun o => inv_apply_2 (submodule_finite_support_basis H 0) o + (H : ℤ) * inv_apply_2 (submodule_finite_support_basis N' 1) o

def difference_index_function_def (N' : ℕ) : saturation_set → ℤ := fun o => inv_apply_2 (submodule_finite_support_basis N' 2) o - inv_apply_2 (submodule_finite_support_basis N' 1) o

def paired_index_functions_vector (H N' : ℕ) : Fin 2 → saturation_set → ℤ := ![weighted_index_function_def H N', difference_index_function_def N']

end additive_combinatorics_sieve
