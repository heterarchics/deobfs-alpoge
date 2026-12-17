module

public import Proofs.zmod_sieve_equidistribution
public import Proofs.sieve_domination_bounds
public import Proofs.shifted_join_distance_bound
public import Proofs.crt_error_comparison

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {a b : ℕ → ℝ → ℝ≥0}

theorem l2_comparison_between_families (hab : ∀ m μ, a m μ ≤ b m μ) {Q Q' : ℕ} [NeZero Q] [NeZero Q'] (J : w.field_sieve_data sc Q a)
    (J' : w.field_sieve_data sc Q' b) (hQ : (Q' : ℝ) * sc.T ^ 4 ≤ Q) (hT : sieve_condition sc) (pair_second_component : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Le (zmod_add_from_other_mod Q Q') J.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction J'.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction (sieve_decay_power sc 1) := by
  exact pointwise_domination_bounds.le_relation_from_dominated_sequences hab J J' hQ hT

theorem l2_comparison_with_zeta (hab : ∀ m μ, a m μ ≤ b m μ) {Q q : ℕ} [NeZero Q] [NeZero q] (J : w.field_sieve_data sc Q a)
    (h_approx_conditions_3 : w.field_sieve_data sc Q b)
    {Q₂ : ℕ} [NeZero Q₂] (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂) (h_q2_ne_q : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ)) (h_approx_cond_5 : w.field_sieve_data sc Q₂ a)
    {ζ : structure_with_cell_distance_bound w sc q b} (hζ : approximation_structure_zmod_equidistribution_main ζ) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (pair_second_component : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    (hT : sieve_condition sc) :
    Le (zmod_add_from_other_mod Q q) J.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction ζ.toapproximation_data_field_sieve_construction (sieve_decay_power sc 1) := by
  exact shifted_join_bounds.le_property_main_construction hab J h_approx_conditions_3 hQ₂ h_q2_ne_q h_approx_cond_5 hζ hQ pair_second_component hT

theorem tower_comparison_bound : ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {a b : ℕ → ℝ → ℝ≥0},
    (∀ m μ, a m μ ≤ b m μ) → ∀ {q q' Q : ℕ} [NeZero q] [NeZero q'] [NeZero Q] (_J : w.field_sieve_data sc Q a)
    (_J' : w.field_sieve_data sc Q b) {Q₂ : ℕ} [NeZero Q₂] (h_approx_cond_5 : w.field_sieve_data sc Q₂ a) {ζ : structure_with_cell_distance_bound w sc q a} {ζ' : structure_with_cell_distance_bound w sc q' b}, approximation_structure_zmod_equidistribution_main ζ → approximation_structure_zmod_equidistribution_main ζ' →
    (q' : ℝ) * sc.T ^ c ≤ q → (q : ℝ) * sc.T ^ 10 ≤ Q → (Q : ℝ) * sc.T ^ 10 ≤ Q₂ → Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) →
    Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → sieve_condition sc →
    Le (zmod_add_from_other_mod q q') ζ.toapproximation_data_field_sieve_construction ζ'.toapproximation_data_field_sieve_construction (sieve_decay_power sc 2) := by
  exact crt_error_comparison.main_le_comparison

end spectral_character_approximation.zmod_equidistribution_main
