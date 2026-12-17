module
public import Proofs.mollifier_step_functions

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

def capped_ratio (t μ : ℝ) : ℝ := min 1 (max μ 0 / t)

def uncapped_ratio (lam μ : ℝ) : ℝ := max μ 0 / lam

def adjusted_difference (t lam μ : ℝ) : ℝ := 2 * capped_ratio t μ - 1 - 2 * uncapped_ratio lam μ

def weighted_index_function_def (H N' : ℕ) : product_finite_type → ℤ := fun o => lift_vec_to_O (crt_push_filter H 0) o + (H : ℤ) * lift_vec_to_O (crt_push_filter N' 1) o

def difference_index_function_def (N' : ℕ) : product_finite_type → ℤ := fun o => lift_vec_to_O (crt_push_filter N' 2) o - lift_vec_to_O (crt_push_filter N' 1) o

def paired_index_functions_vector (H N' : ℕ) : Fin 2 → product_finite_type → ℤ := ![weighted_index_function_def H N', difference_index_function_def N']

end additive_combinatorics_sieve
