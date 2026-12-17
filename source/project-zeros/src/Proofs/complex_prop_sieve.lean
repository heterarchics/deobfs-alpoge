module
public import Proofs.sieve_hypothesis_bundle
public import Proofs.density_increment_property
public import Proofs.box_counting_bound
public import Proofs.free_lattice_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds

def main_prop_complex : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_real_value US zc : ℝ} {integral_fixed_point_structure Q Q₂ : ℕ} [NeZero integral_fixed_point_structure] [NeZero Q] [NeZero Q₂] {R₀ : ℕ},
    large_params_struct h η β r k₀ → main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc 0 0 0 0 0 →
    4 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 * Q ≤ integral_fixed_point_structure → h * sc.T ^ 2 * Q₂ ≤ Q → h_real_value ≤ Real.log integral_fixed_point_structure →
    Real.log integral_fixed_point_structure ≤ US → 2 * Real.log integral_fixed_point_structure ≤ sc.T ^ (1 / 1000 : ℝ) → zc ≤ Real.log Q₂ → h_real_value ≤ Real.log Q₂ → Real.log Q₂ ≤ US →
    10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q₂ →
    scaled_height h * total_step_count β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ J : ∀ x : integral_section_main Φ β r, w.field_sieve_data sc integral_fixed_point_structure ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η),
      (∀ J₂ : ∀ x : integral_section_main Φ β r, w.field_sieve_data sc Q₂ ((compute_scaled_config (β := β) h η k₀ x).iterative_join h η),
        Le zmod_shift_add (combine_box_elements h Q R₀ (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)) (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J₂ x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)
          ((C * zmod_equidistribution_main.sieve_decay_power sc 6 + C * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (integral_section_main Φ β r)))) ∧
      Le zmod_shift_add (combine_box_elements h Q R₀ (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))
        (approximation_data_field_sieve_construction.scaled_cycle 1 : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q₂)) (C * zmod_equidistribution_main.sieve_decay_power sc 6 * Real.sqrt (Fintype.card (integral_section_main Φ β r))) ∧
      Le (fun a d => zmod_shift_add a (-d)) (combine_box_elements h Q R₀ (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))
        (approximation_data_field_sieve_construction.scaled_cycle 1 : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q₂)) (C * zmod_equidistribution_main.sieve_decay_power sc 6 * Real.sqrt (Fintype.card (integral_section_main Φ β r)))

theorem main_prop_holds_main_sieve_estimate_3 : main_prop_complex := by
  obtain ⟨c₁, C₁, h₁⟩ := density_increment_and_box_le.density_increment_property_holds
  obtain ⟨c₂, C₂, h₂⟩ := density_increment_and_box_le.box_le_property_holds
  refine ⟨max c₁ c₂, max (max C₁ C₂) 0, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_real_value US zc integral_fixed_point_structure Q Q₂ _ _ _ R₀ hN hR bounded_section_degree hQ h_inv_n_pos h_inv_sq_pos hL2 coeff_complex_height_bound h_coeff_bound_9 h_coeff_bound hY hR₁ hR₂ J
  have ho := h₁ hN (main_hypothesis_bundle_main_sieve_estimate.mono (le_max_left _ _) hR) bounded_section_degree hQ h_inv_n_pos h_inv_sq_pos hL2 coeff_complex_height_bound h_coeff_bound_9 h_coeff_bound hY hR₁ hR₂ J
  have hp := h₂ hN (main_hypothesis_bundle_main_sieve_estimate.mono (le_max_right _ _) hR) bounded_section_degree hQ h_inv_n_pos h_inv_sq_pos hL2 coeff_complex_height_bound h_coeff_bound_9 h_coeff_bound hR₁ hR₂ J
  have he : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := Real.rpow_nonneg (by linarith [sc.sc_T_lower_bound]) _
  have h_pow_le_pow : zmod_equidistribution_main.sieve_decay_power sc 5 ≤ zmod_equidistribution_main.sieve_decay_power sc 6 := by
    unfold zmod_equidistribution_main.sieve_decay_power
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [sc.sc_T_lower_bound]) (by norm_num)
  have hη : 0 ≤ η := hN.h_eta_pos_4.le
  have hM := Real.sqrt_nonneg (Fintype.card (integral_section_main Φ β r) : ℝ)
  have r_le_theta := Real.sqrt_nonneg ((r : ℝ) * Θ)
  have valuation_compat_3 : (0 : ℝ) ≤ max (max C₁ C₂) 0 := le_max_right _ _
  have spectrum_map_comp : C₁ ≤ max (max C₁ C₂) 0 := le_trans (le_max_left _ _) (le_max_left _ _)
  have implication_chain : C₂ ≤ max (max C₁ C₂) 0 := le_trans (le_max_right _ _) (le_max_left _ _)
  have h_aeval_eq_2 : C₂ * zmod_equidistribution_main.sieve_decay_power sc 5 * Real.sqrt (Fintype.card (integral_section_main Φ β r)) ≤
      max (max C₁ C₂) 0 * zmod_equidistribution_main.sieve_decay_power sc 6 * Real.sqrt (Fintype.card (integral_section_main Φ β r)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul implication_chain h_pow_le_pow he valuation_compat_3) hM
  refine ⟨fun J₂ => le_monotone_in_delta (ho J₂) ?_, le_monotone_in_delta hp.1 h_aeval_eq_2, le_monotone_in_delta hp.2 h_aeval_eq_2⟩
  exact mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_right spectrum_map_comp (he.trans h_pow_le_pow))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right spectrum_map_comp hη) r_le_theta)) hM

end spectral_character_approximation.main_sieve_estimate
