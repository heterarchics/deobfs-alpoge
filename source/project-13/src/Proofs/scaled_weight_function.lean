import Proofs.graded_index_bound_transference
import Proofs.scaled_tau_covering

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.G
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions
open entropy_decomposition_determinant.module_map_teichmuller.adjugate_partial_update (log_abs_u_over_J_tendsto_limit_adjugate_partial_update_2 log_abs_int_over_J_tendsto_zero eventually_J_abs_u_exp_le_exp_tJ and_of_adjugate_partial_update
  and_of_scaled_J
  independence_of_distinct_coordinates scalar_mul_preserves_adjugate_partial_update)

variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)

def scaled_weight_function (R : ultrafilter_growth_data) (τ : ι → ℝ≥0) : is_norm_on_R2 dep → ℕ → ℝ
  | (β, false) => fun i => τ (partition_block.fst_2 β) * R.J i
  | (_, true) => R.log_J_squared

variable {dep} {R : ultrafilter_growth_data} {τ : ι → ℝ≥0} {Z : is_norm_on_R2 dep → indexed_integer_family_abbrev} {y : ι → integer_sequences}

variable {a b c : ℕ → ℕ} (W : main_structure_measure_minkowski_constructions R a b c)

variable {W} (hn : 0 < R.n) (hd : ∀ l, dep l ≤ R.n) (hτ : ∀ l, 0 < τ l ∧ τ l < 2)
  (h : R.indexed_family_independence Z (scaled_weight_function dep R τ))
  (hy : valid_params_structure R τ y)
include hn hd hτ h

end bounded_height_framework.G
