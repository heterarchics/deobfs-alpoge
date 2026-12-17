module

public import Proofs.zmod_sieve_equidistribution
public import Proofs.diophantine_approximation_bound_3
public import Proofs.sieve_zeta_extension
public import Proofs.shear_matrix_equidistribution

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context}

theorem clipping_lemma : ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {q q' Q : ℕ} [NeZero q] [NeZero q'] [NeZero Q]
    {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}, sieve_condition sc → θ ≤ 1 → q' ∣ q → (q' : ℝ) * sc.T ^ c ≤ q →
    (q : ℝ) * sc.T ^ 10 ≤ Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
    Nonempty (w.field_sieve_data sc Q a) → Nonempty (w.field_sieve_data sc Q fun m μ => min (a m μ) θ) →
    Nonempty (w.field_sieve_data sc Q fun m μ => a m μ - θ) →
    (∃ ζ' : structure_with_cell_distance_bound w sc q' (fun m μ => min (a m μ) θ), approximation_structure_zmod_equidistribution_main ζ') →
    ∀ {Q₂ : ℕ} [NeZero Q₂], (Q : ℝ) * sc.T ^ 10 ≤ Q₂ → Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) →
    Nonempty (w.field_sieve_data sc Q₂ a) → Nonempty (w.field_sieve_data sc Q₂ fun m μ => min (a m μ) θ) →
    Nonempty (w.field_sieve_data sc Q ((1 / 2 : ℝ≥0) • (a + fun m μ => min (a m μ) θ))) →
    (∃ h_cell_distance_bound : structure_with_cell_distance_bound w sc q ((1 / 2 : ℝ≥0) • (a + fun m μ => min (a m μ) θ)), approximation_structure_zmod_equidistribution_main h_cell_distance_bound) →
    Nonempty (w.field_sieve_data sc q fun m μ => min (a m μ) θ) →
    ∀ (J : w.field_sieve_data sc q a) (J' : w.field_sieve_data sc q fun m μ => a m μ - θ),
    corner_distance_structure (scale_tower θ J.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) J'.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction (sieve_decay_power sc 4) := by
  obtain ⟨c, hc⟩ := existence_of_constant_c
  refine ⟨c, ?_⟩
  intro w sc q q' Q _ _ _ a θ hT hθ hdvd hq hQ pair_second_component a_sq_le_j h_in_restrict_support j_prime_eq_j hcell Q₂ _ hQ₂ h_q2_ne_q h_extra_cond_2 hypothesis_14 h_shift_le_out hbound_2 h_bound_95 J J'
  have h_q_exists_3 : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have analytic_approx : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ (by linarith [sc.sc_T_lower_bound])
    have h_mem_3 : (q : ℝ) ≤ Q := le_trans (le_mul_of_one_le_right zero_character_bounded_denominator.le analytic_approx) hQ
    exact le_trans (Real.log_le_log zero_character_bounded_denominator h_mem_3) pair_second_component
  obtain ⟨ζ, h_exp_arg_eq_zeta, hζ⟩ := exists_zeta_with_given_properties hT h_q_exists_3 J
  obtain ⟨h_shifted_approx_struct, h_zeta_4, h_range_base⟩ := exists_zeta_with_given_properties hT h_q_exists_3 J'
  obtain ⟨lie_exp_nilpotent_decomposition⟩ := h_bound_95
  obtain ⟨h_cell_bound_b, -, h_transitive⟩ := exists_zeta_with_given_properties hT h_q_exists_3 lie_exp_nilpotent_decomposition
  have h := hc hT hθ hdvd hq hQ pair_second_component a_sq_le_j h_in_restrict_support j_prime_eq_j hcell hQ₂ h_q2_ne_q h_extra_cond_2 hypothesis_14 h_shift_le_out hbound_2 hζ h_transitive h_range_base
  rw [h_exp_arg_eq_zeta, h_zeta_4] at h
  exact h

end spectral_character_approximation.zmod_equidistribution_main
