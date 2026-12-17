module
public import Proofs.galois_field_counting_step
public import Proofs.truncation_sum_preservation
public import Proofs.davenport_prime_sum_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
namespace filtration_data_field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem davenport_regularized_bound {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S G l : ℝ} (hreg : w.ultrafilter_growth_data ω S G)
    (log_witness_bound : ∀ P ∈ ω.S, Real.log P ≤ S) : shrink_property_field_galois_counting w ω S G l := by
  intro β e q q' _ _ B err he hq hq' h_eq_q hB h_sum_bound_3 h
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  have h' := main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.convex_combination_toward_point hreg (additive_combinatorics_sieve.filtration_data_field_galois_approximation.davenport_prime_sum_bound hS1 log_witness_bound he) (by simp; linarith [hreg.1.1]) hq hq'
    (fun _ => h_eq_q) hB h_sum_bound_3 h
  refine monotone_sieve_error_approximation w h' ?_ le_rfl
  have : S ^ 30 ≤ S ^ 45 := pow_le_pow_right₀ hS1 (by norm_num)
  linarith

end filtration_data_field_galois_approximation
end additive_combinatorics_sieve.Field.field_galois_approximation
