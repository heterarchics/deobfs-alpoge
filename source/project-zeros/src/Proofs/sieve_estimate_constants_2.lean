module
public import Proofs.uniform_bilinear_est
public import Proofs.main_sieve_estimate_2
public import Proofs.main_sieve_estimate
public import Proofs.parametric_estimate_main
public import Proofs.good_point_box_construction

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds

def main_prop_statement_main_sieve_estimate_2 : Prop :=
  ∃ (c : ℕ) (C C₁ C₂ C₃ C₄ : ℝ), ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q q₁ q' : ℕ} [NeZero q] [NeZero q₁] [NeZero q'] {local_embedding : Φ × Fin (r + 1) → grid_function_type} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ S Λ e def_growth_condition S₁ radius_val z : ℝ} {R₀ : ℕ} {Θ h_real_value US zc : ℝ} {q₂ : ℕ} [NeZero q₂] {ε : ℝ},
    large_params_struct h η β r k₀ → zmod_equidistribution_main.sieve_condition sc →
    ∀ s : sieve_construction_estimates.weight_structure_sieve_construction_estimates w sc h η β r Φ q q₁ local_embedding k₀ D R o ν lo U δ δ₁ S Λ e,
    4 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 * q' ≤ q → sc.T ^ C ≤ q' →
    matrix_word_data.parameter_constraints_predicate_height_bounds def_growth_condition S₁ radius_val → Real.log q ≤ z → 1 ≤ z →
    scaled_height h * total_step_count β r * (C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (ceiling_step_count β r + 1) + C * Real.sqrt (ceiling_step_count β r + 1) * (o + 1)) + 2 ≤ R₀ → (R₀ : ℝ) ≤ h * sc.T →
    C * total_step_count β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (ceiling_step_count β r + 1) ≤ S₁ → total_step_count β r * (ceiling_step_count β r + 1) ^ 2 * D ≤ def_growth_condition / 10 ^ 10 →
    0 ≤ R → 1 ≤ S₁ →
    main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc δ δ₁ o e Λ → 2 * U ≤ sc.T ^ (1 / 1000 : ℝ) →
    zc ≤ Real.log q₂ → 4 ^ ceiling_step_count β r * sc.T ^ c * q₂ ≤ q₁ → (q₂ : ℝ) * sc.T ^ 20 ≤ q' →
    Real.log (∏ _x : integral_section_main Φ β r, (q : ℝ)) ≤ S →
    Real.log (∏ _x : integral_section_main Φ β r, (q : ℝ)) ≤ sc.T ^ (1 / 2000 : ℝ) →
    (shift_invariance_bounds (combine_box_elements h q' R₀ (lift_scaled_box (β := β) s.y)) (R₀ / (scaled_height h * total_step_count β r) + C₁ * (Real.sqrt (ceiling_step_count β r + 1) * o + radius_val + 1))
      ((∑ l, (normalized_level_factor β r l : ℝ)) * D + C₁ * scaled_height h * total_step_count β r * (ceiling_step_count β r + 1) * (ν + o + 1) ^ 2 +
        C₁ * R₀ * Real.log (2 * R₀) / (scaled_height h * total_step_count β r) + C₁ * (ceiling_step_count β r + 1) ^ 2 * S₁ ^ 6 * Real.log def_growth_condition)
      (C₁ * (Real.sqrt (ceiling_step_count β r + 1) * o + radius_val + 1 / (scaled_height h * total_step_count β r)))) ∧
    valuation_ordering_property (combine_box_elements h q' R₀ (lift_scaled_box (β := β) s.y)) S 2 (2 / (scaled_height h * total_step_count β r)) ∧
    (zmod_equidistribution_main.lwe_rounding_error_bound sc (fun x : integral_section_main Φ β r => (apply_scaled_map (β := β) h η local_embedding x).iterative_join h η)
      (combine_box_elements h q' R₀ (lift_scaled_box (β := β) s.y)) lo (U - C₂ * Real.log sc.T - 2 * ceiling_step_count β r)
      (δ + C₂ * zmod_equidistribution_main.sieve_decay_power sc 7 + C₂ * η * Real.sqrt (r * Θ) + C₂ * Real.sqrt (ceiling_step_count β r + 1) * o + C₂ * radius_val)) ∧
    (h_real_value ≤ Real.log q → 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * (q' : ℝ) → ∀ J : ∀ α : Φ × Fin (r + 1), w.field_sieve_data sc q ((local_embedding α).iterative_join h η),
      corner_distance_structure s.y (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ε * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) →
      ∀ J' : ∀ x : integral_section_main Φ β r, w.field_sieve_data sc q' ((apply_scaled_map (β := β) h η local_embedding x).iterative_join h η),
        corner_distance_structure (combine_box_elements h q' R₀ (lift_scaled_box (β := β) s.y)) (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J' x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)
          ((C₃ * ε + C₃ * zmod_equidistribution_main.sieve_decay_power sc 7 + C₃ * η * Real.sqrt (r * Θ) + C₃ * Real.sqrt (ceiling_step_count β r + 1) * o + C₃ * radius_val) * Real.sqrt (Fintype.card (integral_section_main Φ β r)) + C₃ * (Real.sqrt (ceiling_step_count β r + 1) * (o + radius_val) + 1 / (scaled_height h * total_step_count β r) + zmod_equidistribution_main.sieve_decay_power sc 7))) ∧
    (∀ ζ : ∀ x : integral_section_main Φ β r, structure_with_cell_distance_bound w sc q₂ ((compute_scaled_config (β := β) h η k₀ x).iterative_join h η), (∀ x, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ x)) →
      Le zmod_shift_add (combine_box_elements h q' R₀ (lift_scaled_box (β := β) s.y)) (approximation_data_field_sieve_construction.iInf_mem_x fun x => (ζ x).toapproximation_data_field_sieve_construction)
        ((8 * δ₁ + C₄ * zmod_equidistribution_main.sieve_decay_power sc 8 + C₄ * η * Real.sqrt (r * Θ) + C₄ * Real.sqrt (ceiling_step_count β r + 1) * o + C₄ * radius_val +
          C₄ * (ceiling_step_count β r + 1) * (e + Λ * additive_combinatorics_sieve.sqrt_three_tau_power_plus_tau_h (sc.T ^ (-3 : ℝ)) S)) * Real.sqrt (Fintype.card (integral_section_main Φ β r))))

theorem main_prop_holds_main_sieve_estimate_2 : main_prop_statement_main_sieve_estimate_2 := by
  obtain ⟨C₁, h₁⟩ := uniform_bilinear_estimate_proved
  obtain ⟨c₂, C₂, h₂⟩ := main_prop_proved
  obtain ⟨c₃, C₃, h₃⟩ := main_sieve_estimate_proved
  obtain ⟨c₄, C₄, h₄⟩ := main_parametric_estimate_proved
  refine ⟨max c₂ (max c₃ c₄), max (max C₁ C₂) (max C₃ C₄), C₁, C₂, C₃, C₄, ?_⟩
  intro w sc h η β r Φ _ _ q q₁ q' _ _ _ local_embedding k₀ D R o ν lo U δ δ₁ S Λ e def_growth_condition S₁ radius_val z R₀ Θ h_real_value US zc q₂ _ ε
    hN hT s hq h_witness_7 parameter_constraints_main hz coordinate_satisfies_H hR₀ h_main_result_11 hS₁ hD r_nonneg hS1 quadratic_fourier_bound threshold_bound_indexing_construction coeff_complex_height_bound hq₂ h_in_weight_submodule h_bilinear_bound_2 h_log_repr_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 10 ^ 5000) hT.1
  have hA : 0 ≤ (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) :=
    add_nonneg (by linarith) (mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg hS1))
  have hB : (0 : ℝ) ≤ ceiling_step_count β r + 1 := by positivity
  have ha : 0 ≤ scaled_height h * total_step_count β r := by
    have := hN.h_pos
    unfold scaled_height
    positivity
  have key : ∀ index_type_d : ℝ, index_type_d ≤ max (max C₁ C₂) (max C₃ C₄) →
      sc.T ^ index_type_d ≤ (q' : ℝ) ∧ scaled_height h * total_step_count β r * (index_type_d * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (ceiling_step_count β r + 1) +
          index_type_d * Real.sqrt (ceiling_step_count β r + 1) * (o + 1)) + 2 ≤ R₀ ∧
        index_type_d * total_step_count β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (ceiling_step_count β r + 1) ≤ S₁ := by
    intro index_type_d h_coeff_bound_8
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_coeff_bound_8 hA) hB
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h_coeff_bound_8 (Nat.cast_nonneg (total_step_count β r))) hA) hB
    refine ⟨le_trans (Real.rpow_le_rpow_of_exponent_le analytic_approx h_coeff_bound_8) h_witness_7, le_trans ?_ hR₀, le_trans ?_ hS₁⟩
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_coeff_bound_8 (Real.sqrt_nonneg (ceiling_step_count β r + 1)))
      (by linarith [quadratic_fourier_bound.offset_nonneg] : (0 : ℝ) ≤ o + 1)
    · linarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) ha]
    · exact h3
  have k₁ := key C₁ (le_trans (le_max_left _ _) (le_max_left _ _))
  have k₂ := key C₂ (le_trans (le_max_right _ _) (le_max_left _ _))
  have k₃ := key C₃ (le_trans (le_max_left _ _) (le_max_right _ _))
  have k₄ := key C₄ (le_trans (le_max_right _ _) (le_max_right _ _))
  have h_derivation_taylor : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ analytic_approx) quadratic_fourier_bound.env.t_upper_bound
  have h_c_sq_bound : (sc.T : ℝ) ^ c₄ ≤ sc.T ^ (max c₂ (max c₃ c₄)) :=
    pow_le_pow_right₀ analytic_approx (le_trans (le_max_right c₃ c₄) (le_max_right c₂ _))
  have h_e2 : 4 ^ ceiling_step_count β r * sc.T ^ c₄ * (q₂ : ℝ) ≤ q₁ := le_trans (by gcongr) hq₂
  exact ⟨h₁ hN hT h_derivation_taylor s hq k₁.1 parameter_constraints_main hz coordinate_satisfies_H k₁.2.1 h_main_result_11 k₁.2.2 hD r_nonneg quadratic_fourier_bound.offset_nonneg,
    valuation_ordering_from_box_construction hN.h_pos hN.h_r_ge_one_2 R₀ _ h_bilinear_bound_2,
    h₂ hN hT s hq k₂.1 parameter_constraints_main hz coordinate_satisfies_H k₂.2.1 h_main_result_11 k₂.2.2 hD (quadratic_fourier_bound.mono (le_max_left _ _)) threshold_bound_indexing_construction,
    fun apply_monotone_id frobenius_power_eq => h₃ (ε := ε) hN hT s hq k₃.1 parameter_constraints_main hz apply_monotone_id coordinate_satisfies_H k₃.2.1 h_main_result_11 k₃.2.2 hD
      (quadratic_fourier_bound.mono (le_trans (le_max_left _ _) (le_max_right _ _))) frobenius_power_eq,
    h₄ hN hT s hq k₄.1 parameter_constraints_main hz coordinate_satisfies_H k₄.2.1 h_main_result_11 k₄.2.2 hD
      (quadratic_fourier_bound.mono (le_trans (le_max_right _ _) (le_max_right _ _))) coeff_complex_height_bound h_e2 h_in_weight_submodule h_bilinear_bound_2 h_log_repr_bound⟩

end spectral_character_approximation.main_sieve_estimate
