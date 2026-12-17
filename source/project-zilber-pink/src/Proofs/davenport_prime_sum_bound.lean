module
public import Proofs.sieve_modulus_iteration
public import Proofs.additive_combinatorics_sieve_12

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
namespace chain_of_boxes
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem davenport_prime_sum_bound {ω : prime_weight_structure} {S l : ℝ} (hS : 1 ≤ S) (log_witness_bound : ∀ P ∈ ω.S, Real.log P ≤ S) {e : ℝ → ℝ≥0}
    (he : error_function_conditions l e) :
    bounded_coefficient_condition_additive_combinatorics_sieve ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector fun μ => e (μ / l)) := by
  obtain ⟨hm, h1, -, -⟩ := he
  refine ⟨fun P _ => ⟨fun _ => ⟨fun m => ?_, ⟨1, fun m μ => ?_⟩, fun m μ => ?_, fun m hm1 => ?_⟩, fun _ m μ => ?_⟩, ?_⟩
  · unfold zero_or_gamma_selector
    dsimp only
    split_ifs
    · exact hm.comp (measurable_id.div_const l)
    · exact measurable_const
  · unfold zero_or_gamma_selector
    dsimp only
    split_ifs
    · exact h1 _
    · exact zero_le_one
  · unfold zero_or_gamma_selector
    simp
  · unfold zero_or_gamma_selector
    dsimp only
    rw [if_neg (by omega)]
  · unfold zero_or_gamma_selector
    dsimp only
    split_ifs
    · exact le_trans (by exact_mod_cast h1 _) hS
    · simp only [Pi.zero_apply, NNReal.coe_zero]; linarith
  · exact ⟨by simpa using hS, fun P hP => by simpa using log_witness_bound P hP⟩

theorem davenport_regularized_bound {w : main_construction_data_additive_combinatorics_sieve} {ω : prime_weight_structure} {S G l : ℝ} (hreg : ultrafilter_growth_data ω S G)
    (log_witness_bound : ∀ P ∈ ω.S, Real.log P ≤ S) : shrink_property_field_galois_counting w ω S G l := by
  intro e q q' _ _ B err he hq hq' h_eq_q hB h_sum_bound_4 h
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1]
  have h' := main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.special_vector_sum_or_zero hreg (davenport_prime_sum_bound hS1 log_witness_bound he) (by simp; linarith [hreg.1]) hq hq' (fun _ => h_eq_q) hB h_sum_bound_4 h
  refine monotone_sieve_error_approximation w h' ?_ le_rfl
  have : S ^ 30 ≤ S ^ 45 := pow_le_pow_right₀ hS1 (by norm_num)
  linarith

end chain_of_boxes
end additive_combinatorics_sieve
