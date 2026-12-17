module

public import Proofs.sieve_weighted_bounds
public import Proofs.field_existence_threshold
public import Proofs.diophantine_approx_bound_5
public import Proofs.threshold_existence_inequality
public import Proofs.b_lipschitz_subadditivity

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.diophantine_approximation_threshold

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem field_existence_bound (hH : additive_combinatorics_sieve.Field.field_galois_approximation.uniform_nonempty_property L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ threshold_n : ℕ, c₀ ≤ threshold_n → ∀ (scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework), x₀ ≤ tendsto_to_zero_transverse_tendsto.x →
    ∀ p ∈ R.special_primes_attached, ∀ (X : R.irreducible_complex_representation_data → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q) (full_theorem_hypotheses_bundle : Fin tendsto_to_zero_transverse_tendsto.I → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q'), R.independence_condition_independence_sieve_construction X full_theorem_hypotheses_bundle →
      haveI := tendsto_to_zero_transverse_tendsto.q_ne_zero_2
      ∑ k, (R.dense_embedding p.1).b (R.ℛ.sieve_map_definition ((R.L' p).mk_word ((R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k))) tendsto_to_zero_transverse_tendsto.q (X k))
          ((R.dense_embedding p.1).base_point (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle)) - tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.a₀ * tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) / 2 ≤
        (R.dense_embedding p.1).b (R.construct_height_function X) ((R.dense_embedding p.1).base_point (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, h₁⟩ := sub_3.field_existence_threshold_sub hH β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := sub_3.diophantine_approximation_bound_sub (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₃, h₃⟩ := spectral_character_approximation.threshold_existence_2.existence_of_threshold_c (L := L) β₀ A a K₀ Q cH
  refine ⟨max c₁ (max c₂ c₃), fun threshold_n hc scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := h₁ threshold_n (le_trans (le_max_left _ _) hc) scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  obtain ⟨x₂, hx₂⟩ := h₂ threshold_n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc) scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  obtain ⟨x₃, hx₃⟩ := h₃ threshold_n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc) scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  refine ⟨max 16 (max x₁ (max x₂ x₃)), fun tendsto_to_zero_transverse_tendsto R hx p hp X full_theorem_hypotheses_bundle left_kernel_of_one_minus_eps => ?_⟩
  have h_lower_bound_43 : (16 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_max_left _ _) hx
  have hxm : max x₁ (max x₂ x₃) ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_max_right _ _) hx
  have hS := hx₁ tendsto_to_zero_transverse_tendsto R (le_trans (le_max_left _ _) hxm) p hp X full_theorem_hypotheses_bundle left_kernel_of_one_minus_eps
  obtain ⟨hvol, hN⟩ := hx₂ tendsto_to_zero_transverse_tendsto R (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxm) p hp X full_theorem_hypotheses_bundle left_kernel_of_one_minus_eps
  have hD := hx₃ tendsto_to_zero_transverse_tendsto R (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hxm) p X full_theorem_hypotheses_bundle left_kernel_of_one_minus_eps
  haveI := tendsto_to_zero_transverse_tendsto.q_ne_zero_2
  have hlip := spectral_character_approximation.b_lipschitz_subadditivity.b_lipschitz (R.dense_embedding p.1)
    (span_of_finset_pairwise Finset.univ fun k => R.ℛ.sieve_map_definition ((R.L' p).mk_word ((R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k))) tendsto_to_zero_transverse_tendsto.q (X k)) (R.construct_height_function X) hvol
  rw [dist_comm] at hlip
  generalize h_norm_bound_18 : dist (R.construct_height_function X)
    (span_of_finset_pairwise Finset.univ fun k => R.ℛ.sieve_map_definition ((R.L' p).mk_word ((R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k))) tendsto_to_zero_transverse_tendsto.q (X k)) = D at hD hlip
  generalize h_det_nonzero : dist ((R.dense_embedding p.1).base_point (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle)) filtration_data_field_galois_approximation.o = N at hN hlip
  have hD0 : 0 ≤ D := h_norm_bound_18 ▸ dist_nonneg
  have valuation_bound_submodule_2 : 0 ≤ N := h_det_nonzero ▸ dist_nonneg
  have hxp : 0 < tendsto_to_zero_transverse_tendsto.x := by linarith
  have hI1 : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.I := by exact_mod_cast R.I_pos
  have h_sym_in_implies : 0 < Real.sqrt tendsto_to_zero_transverse_tendsto.I := Real.sqrt_pos.2 (by linarith)
  have ha₀ : 0 ≤ tendsto_to_zero_transverse_tendsto.a₀ := by
    by_contra h
    push_neg at h
    have : tendsto_to_zero_transverse_tendsto.a₀ * Real.sqrt tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.x ^ 4 < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h h_sym_in_implies) (pow_pos hxp 4)
    linarith
  have neg_pow_eq_inv : tendsto_to_zero_transverse_tendsto.x ^ (-25 : ℝ) = (tendsto_to_zero_transverse_tendsto.x ^ 25)⁻¹ := by
    rw [Real.rpow_neg hxp.le, show (25 : ℝ) = ((25 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have opaque_ten_hypothesis_implication_chain : tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) = (tendsto_to_zero_transverse_tendsto.x ^ 8)⁻¹ := by
    rw [Real.rpow_neg hxp.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [neg_pow_eq_inv] at hD
  rw [opaque_ten_hypothesis_implication_chain] at hS ⊢
  have x_pow_25_pos : 0 < tendsto_to_zero_transverse_tendsto.x ^ 25 := pow_pos hxp 25
  have h_x_le_pow8 : 0 < tendsto_to_zero_transverse_tendsto.x ^ 8 := pow_pos hxp 8
  have local_cont_diff_congruence_2 : D ^ 2 * tendsto_to_zero_transverse_tendsto.x ^ 25 ≤ tendsto_to_zero_transverse_tendsto.I := by
    have := mul_le_mul_of_nonneg_right hD x_pow_25_pos.le
    rwa [mul_assoc, inv_mul_cancel₀ x_pow_25_pos.ne', mul_one] at this
  have hN2 : N ^ 2 ≤ tendsto_to_zero_transverse_tendsto.a₀ ^ 2 * tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.x ^ 8 := by
    have h1 := pow_le_pow_left₀ valuation_bound_submodule_2 hN 2
    have h2 : (tendsto_to_zero_transverse_tendsto.a₀ * Real.sqrt tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.x ^ 4) ^ 2 = tendsto_to_zero_transverse_tendsto.a₀ ^ 2 * tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.x ^ 8 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), ← pow_mul]
    linarith
  have h3 : D ^ 2 * N ^ 2 * tendsto_to_zero_transverse_tendsto.x ^ 17 ≤ (tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.a₀) ^ 2 := by
    have h4 : D ^ 2 * N ^ 2 * tendsto_to_zero_transverse_tendsto.x ^ 25 ≤ tendsto_to_zero_transverse_tendsto.I * (tendsto_to_zero_transverse_tendsto.a₀ ^ 2 * tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.x ^ 8) := by
      calc D ^ 2 * N ^ 2 * tendsto_to_zero_transverse_tendsto.x ^ 25 = (D ^ 2 * tendsto_to_zero_transverse_tendsto.x ^ 25) * N ^ 2 := by ring
        _ ≤ tendsto_to_zero_transverse_tendsto.I * N ^ 2 := mul_le_mul_of_nonneg_right local_cont_diff_congruence_2 (sq_nonneg _)
        _ ≤ tendsto_to_zero_transverse_tendsto.I * (tendsto_to_zero_transverse_tendsto.a₀ ^ 2 * tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.x ^ 8) := mul_le_mul_of_nonneg_left hN2 (by linarith)
    have h5 : (D ^ 2 * N ^ 2 * tendsto_to_zero_transverse_tendsto.x ^ 17) * tendsto_to_zero_transverse_tendsto.x ^ 8 ≤ (tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.a₀) ^ 2 * tendsto_to_zero_transverse_tendsto.x ^ 8 := by
      calc (D ^ 2 * N ^ 2 * tendsto_to_zero_transverse_tendsto.x ^ 17) * tendsto_to_zero_transverse_tendsto.x ^ 8 = D ^ 2 * N ^ 2 * tendsto_to_zero_transverse_tendsto.x ^ 25 := by ring
        _ ≤ tendsto_to_zero_transverse_tendsto.I * (tendsto_to_zero_transverse_tendsto.a₀ ^ 2 * tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.x ^ 8) := h4
        _ = (tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.a₀) ^ 2 * tendsto_to_zero_transverse_tendsto.x ^ 8 := by ring
    exact le_of_mul_le_mul_right h5 h_x_le_pow8
  have reduction_coordinate_height_dichotomy : (D * N * (4 * tendsto_to_zero_transverse_tendsto.x ^ 8)) ^ 2 ≤ (tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.a₀) ^ 2 := by
    have h7 : (D * N * (4 * tendsto_to_zero_transverse_tendsto.x ^ 8)) ^ 2 = 16 * (D ^ 2 * N ^ 2 * tendsto_to_zero_transverse_tendsto.x ^ 16) := by ring
    have z_sub_x_ne_zero : 16 * (D ^ 2 * N ^ 2 * tendsto_to_zero_transverse_tendsto.x ^ 16) ≤ D ^ 2 * N ^ 2 * tendsto_to_zero_transverse_tendsto.x ^ 17 := by
      have h_sub_ne_zero : 0 ≤ D ^ 2 * N ^ 2 * tendsto_to_zero_transverse_tendsto.x ^ 16 := by positivity
      calc 16 * (D ^ 2 * N ^ 2 * tendsto_to_zero_transverse_tendsto.x ^ 16) ≤ tendsto_to_zero_transverse_tendsto.x * (D ^ 2 * N ^ 2 * tendsto_to_zero_transverse_tendsto.x ^ 16) :=
            mul_le_mul_of_nonneg_right h_lower_bound_43 h_sub_ne_zero
        _ = D ^ 2 * N ^ 2 * tendsto_to_zero_transverse_tendsto.x ^ 17 := by ring
    linarith
  have eval_sum_result : D * N * (4 * tendsto_to_zero_transverse_tendsto.x ^ 8) ≤ tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.a₀ :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 reduction_coordinate_height_dichotomy
  have hd_one_one : D * N ≤ tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.a₀ * (tendsto_to_zero_transverse_tendsto.x ^ 8)⁻¹ / 4 := by
    have e : tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.a₀ * (tendsto_to_zero_transverse_tendsto.x ^ 8)⁻¹ / 4 = (tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.a₀) / (4 * tendsto_to_zero_transverse_tendsto.x ^ 8) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      ring
    rw [e, le_div_iff₀ (by positivity)]
    linarith
  have h12 := le_abs_self ((R.dense_embedding p.1).b
    (span_of_finset_pairwise Finset.univ fun k => R.ℛ.sieve_map_definition ((R.L' p).mk_word ((R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k))) tendsto_to_zero_transverse_tendsto.q (X k))
    ((R.dense_embedding p.1).base_point (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle)) - (R.dense_embedding p.1).b (R.construct_height_function X) ((R.dense_embedding p.1).base_point (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle)))
  have hmul : D * N = N * D := mul_comm _ _
  linarith

end spectral_character_approximation.diophantine_approximation_threshold

end
