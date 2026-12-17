module

public import Proofs.field_existence_bound
public import Proofs.deep_diophantine_approx
public import Proofs.diophantine_threshold_existence
public import Proofs.integral_approximation_bounds

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem full_sieve_construction.field_lower_bound_on_x (hH : additive_combinatorics_sieve.Field.field_galois_approximation.uniform_nonempty_property L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ threshold_n : ℕ, c₀ ≤ threshold_n → ∀ (scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework), x₀ ≤ tendsto_to_zero_transverse_tendsto.x →
    ∀ (X : R.irreducible_complex_representation_data → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q) (full_theorem_hypotheses_bundle : Fin tendsto_to_zero_transverse_tendsto.I → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q'), R.independence_condition_independence_sieve_construction X full_theorem_hypotheses_bundle →
      ∀ p ∈ R.special_primes_attached,
        ∑ ν : Fin tendsto_to_zero_transverse_tendsto.N, (R.r' * tendsto_to_zero_transverse_tendsto.a₀ * weighted_integral_sum_spectral_character_approximation (Real.log tendsto_to_zero_transverse_tendsto.x) (R.S (.inl ν)) -
            tendsto_to_zero_transverse_tendsto.a₀ / 2 * ∑ τ, ∫ u in (0 : ℝ)..Real.log tendsto_to_zero_transverse_tendsto.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) -
            tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.a₀ * tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) ≤
          (R.dense_embedding p.1).b (R.construct_height_function X) ((R.dense_embedding p.1).base_point (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, h₁⟩ := diophantine_approximation_threshold.field_existence_bound hH β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := diophantine_approximation_threshold.box_expand hH β₀ A a K₀ Q cH
  obtain ⟨c₃, h₃⟩ := diophantine_approximation_threshold.existence_of_threshold_x0_diophantine_approximation_threshold hH β₀ A a K₀ Q cH
  obtain ⟨c₄, h₄⟩ := diophantine_approximation_threshold.main_approximation_inequality_diophantine_approximation_threshold (L := L) β₀ A a K₀ Q cH
  refine ⟨max (max c₁ c₂) (max c₃ c₄), fun threshold_n hc scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B => ?_⟩
  obtain ⟨x₁, g₁⟩ := h₁ threshold_n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc) scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  obtain ⟨x₂, g₂⟩ := h₂ threshold_n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc) scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  obtain ⟨x₃, g₃⟩ := h₃ threshold_n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc) scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  obtain ⟨x₄, g₄⟩ := h₄ threshold_n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc) scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  refine ⟨max (max (max x₁ x₂) (max x₃ x₄)) 1, fun tendsto_to_zero_transverse_tendsto R hx X full_theorem_hypotheses_bundle h_encard_le p hp => ?_⟩
  have hx0 : max (max x₁ x₂) (max x₃ x₄) ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_max_left _ _) hx
  have hx1 : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_max_right _ _) hx
  have hB := g₁ tendsto_to_zero_transverse_tendsto R (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx0) p hp X full_theorem_hypotheses_bundle h_encard_le
  have hP := g₂ tendsto_to_zero_transverse_tendsto R (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx0) p hp X full_theorem_hypotheses_bundle h_encard_le
  have hF := g₃ tendsto_to_zero_transverse_tendsto R (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx0) p hp X full_theorem_hypotheses_bundle h_encard_le
  have hN := g₄ tendsto_to_zero_transverse_tendsto R (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx0) p hp
  have hε0 : 0 ≤ (tendsto_to_zero_transverse_tendsto.I : ℝ) * tendsto_to_zero_transverse_tendsto.a₀ * tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) := by
    have one_point_weighted_sum_probabilistic_independence_bounds : (0 : ℝ) ≤ R.Z := le_trans (by norm_num) R.lower_bound_z
    have hh : 0 ≤ tendsto_to_zero_transverse_tendsto.h := le_trans (pow_nonneg one_point_weighted_sum_probabilistic_independence_bounds _) R.sieve_height_bound
    have ha : 0 ≤ tendsto_to_zero_transverse_tendsto.a₀ := by unfold sieve_data_spectral_character_approximation.a₀; exact mul_nonneg hh (by linarith)
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ha) (Real.rpow_nonneg (by linarith) _)
  set ε : ℝ := (tendsto_to_zero_transverse_tendsto.I : ℝ) * tendsto_to_zero_transverse_tendsto.a₀ * tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) with hε
  have hI : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.I := by exact_mod_cast R.I_pos
  have hcard : (Fintype.card R.irreducible_complex_representation_data : ℝ) * (ε / (2 * (Fintype.card R.irreducible_complex_representation_data : ℝ))) ≤ ε / 2 := by
    rcases Nat.eq_zero_or_pos (Fintype.card R.irreducible_complex_representation_data) with h0 | h0
    · rw [h0, Nat.cast_zero, zero_mul]; linarith
    · have hc0 : (0 : ℝ) < Fintype.card R.irreducible_complex_representation_data := Nat.cast_pos.mpr h0
      rw [show (Fintype.card R.irreducible_complex_representation_data : ℝ) * (ε / (2 * (Fintype.card R.irreducible_complex_representation_data : ℝ))) = ε / 2 * ((Fintype.card R.irreducible_complex_representation_data : ℝ) / (Fintype.card R.irreducible_complex_representation_data : ℝ)) by ring, div_self hc0.ne', mul_one]
  have hcs : (Fintype.card R.irreducible_complex_representation_data : ℝ) = (tendsto_to_zero_transverse_tendsto.N : ℝ) + (Fintype.card (Fin tendsto_to_zero_transverse_tendsto.I × Fin R.chain_module_at_index) : ℝ) := by
    simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
  have hsum : (tendsto_to_zero_transverse_tendsto.N : ℝ) * (ε / (4 * (Fintype.card R.irreducible_complex_representation_data : ℝ))) + (tendsto_to_zero_transverse_tendsto.N : ℝ) * (ε / (4 * (Fintype.card R.irreducible_complex_representation_data : ℝ))) +
      (Fintype.card (Fin tendsto_to_zero_transverse_tendsto.I × Fin R.chain_module_at_index) : ℝ) * (ε / (2 * (Fintype.card R.irreducible_complex_representation_data : ℝ))) ≤ ε / 2 := by
    have h2 : (tendsto_to_zero_transverse_tendsto.N : ℝ) * (ε / (4 * (Fintype.card R.irreducible_complex_representation_data : ℝ))) + (tendsto_to_zero_transverse_tendsto.N : ℝ) * (ε / (4 * (Fintype.card R.irreducible_complex_representation_data : ℝ))) +
        (Fintype.card (Fin tendsto_to_zero_transverse_tendsto.I × Fin R.chain_module_at_index) : ℝ) * (ε / (2 * (Fintype.card R.irreducible_complex_representation_data : ℝ))) = ((tendsto_to_zero_transverse_tendsto.N : ℝ) + (Fintype.card (Fin tendsto_to_zero_transverse_tendsto.I × Fin R.chain_module_at_index) : ℝ)) * (ε / (2 * (Fintype.card R.irreducible_complex_representation_data : ℝ))) := by ring
    rw [h2, ← hcs]; exact hcard
  have a1 := Finset.sum_le_sum (s := Finset.univ) fun ν _ => hN ν
  have h_digit_weighted := Finset.sum_le_sum (s := Finset.univ) fun ν _ => hF ν
  have a2 := Finset.sum_le_sum (s := Finset.univ) fun bi _ => hP bi
  simp only [Fintype.sum_sum_type] at hB
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    smul_neg] at a1 h_digit_weighted a2 hB ⊢
  linarith

end spectral_character_approximation
