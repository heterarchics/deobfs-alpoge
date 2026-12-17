module
public import Proofs.matrix_sieve_construction
import Proofs.fin2_log_estimate

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem main_bound_under_log_condition (w : main_construction_data_additive_combinatorics_sieve) {ω : prime_weight_structure} {S G : ℝ} (hreg : ultrafilter_growth_data ω S G) {n : ℕ} {V : Fin 2 → product_finite_type → ℤ}
    {q lattice_reindexing_linear_maps : ℕ} [NeZero q] (hR : field_condition_prop ω S n V q lattice_reindexing_linear_maps) (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    averaging_step w ω S G n V := by
  exact galois_sieve_regularity.existence_of_good_bound_galois_sieve_regularity w hreg hR hn

theorem main_bound_with_q_parameter (w : main_construction_data_additive_combinatorics_sieve) {ω : prime_weight_structure} {S G : ℝ} (hreg : ultrafilter_growth_data ω S G) {n : ℕ} {V : Fin 2 → product_finite_type → ℤ}
    {q lattice_reindexing_linear_maps : ℕ} [NeZero q] (hR : field_condition_prop ω S n V q lattice_reindexing_linear_maps) (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    galois_twist_property w ω S G n V q := by
  exact galois_sieve_regularity.main_estimate_under_log_bound w hreg hR hn

end additive_combinatorics_sieve
