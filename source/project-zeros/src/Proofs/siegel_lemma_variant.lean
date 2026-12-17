module

public import Proofs.scaled_threshold_indicator_defs
public import Proofs.predicate_height_bounds
public import Proofs.zmod_sum_cardinality_bounds
public import Proofs.spectral_eigenvalue_bounds
public import Proofs.sieve_parity_spectral_tools

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.sieve_parity_and_spectral_tools

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair

theorem siegel_lemma_variant_sieve_parity_and_spectral_tools : ∃ c : ℕ, ∀ {h₀ : ℕ} {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → grid_function_type} {q : σ × Fin (2 ^ h₀) → ℕ} [∀ x, NeZero (q x)]
    {D R o ε S S₁ radius_val : ℝ},
    zmod_equidistribution_main.sieve_condition sc → sc.e ≤ (sc.T ^ c)⁻¹ → zeta_root_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) → 0 < h → 0 < η → k₀ ≤ k₁ →
    (∀ x, zc ≤ Real.log (q x)) → (∀ x, Real.log (q x) ≤ z) → 1 ≤ z →
    2 ^ h₀ * (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → matrix_word_data.parameter_constraints_predicate_height_bounds S S₁ radius_val → R ≤ S₁ / 2 →
    2 ^ h₀ * (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ x, Real.log (q x) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → 1 ≤ Fintype.card σ → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    U ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ s : approximation_data_admissible_function_sieve w sc h η (min_scaled_offset_function h₀ P) q D R o ε,
      ∃ s' : approximation_data_admissible_function_sieve w sc h η (binary_threshold_indicator h₀ P) q D R o (ε + Real.sqrt (m * ((k₁ - k₀ : ℤ) * η) / 2 ^ h₀) + o₁ sc),
        s'.y = s.y ∧ ∀ δ : ℝ, zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η (min_scaled_offset_function h₀ P)) s.y lo U δ →
          zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η (binary_threshold_indicator h₀ P)) s'.y lo (U - 5 * Real.log sc.T) (2 * δ + zmod_equidistribution_main.sieve_decay_level3 sc) := by
  obtain ⟨c, hc⟩ := main_sieve_comparison_sieve_parity_and_spectral_tools
  refine ⟨c, ?_⟩
  intro h₀ w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ radius_val hT he hS hP hh hη hk coeff_complex_height_bound hz coordinate_satisfies_H hcard
    h_matrix_eq hR hS₁ hD tail_in_u hlo linarith_step h_derivation_in extension_defect hU s
  have card_bound_10 : (Fintype.card (σ × Fin (2 ^ h₀)) : ℝ) = 2 ^ h₀ * (Fintype.card σ : ℝ) := by
    simp [Fintype.card_prod, Fintype.card_fin, mul_comm]
  have hk' : (0 : ℝ) ≤ ((k₁ - k₀ : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.mpr hk
  have hX : (0 : ℝ) ≤ m * ((k₁ - k₀ : ℤ) * η) := by positivity
  have hsum : ∑ x : σ × Fin (2 ^ h₀),
      zmod_equidistribution_main.energy_difference sc.n (approx_bound_fn h η (min_scaled_offset_function h₀ P) x) (approx_bound_fn h η (binary_threshold_indicator h₀ P) x) ≤
        (Fintype.card (σ × Fin (2 ^ h₀)) : ℝ) * Real.sqrt (m * ((k₁ - k₀ : ℤ) * η) / 2 ^ h₀) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), card_bound_10, Fintype.sum_prod_type]
    calc _ ≤ ∑ _α : σ, (m * ((k₁ - k₀ : ℤ) * η) : ℝ) :=
          Finset.sum_le_sum fun α _ => sum_chi_squared_bound sc.n h₀ hP hh hη hk α
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp
  have h_witness_63 : 1 ≤ Fintype.card (σ × Fin (2 ^ h₀)) := by
    rw [Fintype.card_prod, Fintype.card_fin]; exact Nat.mul_pos h_derivation_in (Nat.two_pow_pos _)
  obtain ⟨s', hs'⟩ := hc (binary_threshold_indicator h₀ P) (Real.sqrt (m * ((k₁ - k₀ : ℤ) * η) / 2 ^ h₀)) hT he hS
    (product_fin h₀ hP) coeff_complex_height_bound hz coordinate_satisfies_H (by rw [card_bound_10]; exact hcard) h_matrix_eq hR (by rw [card_bound_10]; exact hS₁) hD tail_in_u
    hlo linarith_step h_witness_63 extension_defect (Real.sqrt_nonneg _) (product_fin_variant h₀ hP) hsum s
  refine ⟨s', hs', fun δ hδ => ?_⟩
  rw [hs']
  have h_log_abs_norm : 0 ≤ Real.log sc.T := Real.log_nonneg (le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1)
  refine zmod_equidistribution_main.parameter_reduction_with_error hT ?_ ?_ hU s.y ?_ hδ
  · rw [card_bound_10]
    have h0 : (0 : ℝ) ≤ 2 ^ h₀ * (Fintype.card σ : ℝ) := by positivity
    exact le_trans (le_mul_of_one_le_right h0 coordinate_satisfies_H) hcard
  · intro x j μ
    simp only [approx_bound_fn, grid_function_type.iterative_join]
    split_ifs
    · exact lower_bound_le_upper_bound_sieve_parity_and_spectral_tools h₀ P x j _
    · exact le_rfl
  · intro Q _ _ hQ x
    exact ⟨(hS _ (product_fin h₀ hP x)).1 (Q x) (hQ x).1 (by linarith [(hQ x).2]),
      (hS _ (product_fin_variant h₀ hP x)).1 (Q x) (hQ x).1 (by linarith [(hQ x).2])⟩

end spectral_character_approximation.main_sieve_estimate.sieve_parity_and_spectral_tools
