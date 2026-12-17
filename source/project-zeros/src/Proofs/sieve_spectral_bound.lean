module

public import Proofs.large_sieve_inequality_2
public import Proofs.prime_sum_equidistribution
public import Proofs.sieve_sum_log_bound
public import Proofs.spectral_approximation_threshold
public import Proofs.sqrt_sum_bound_2
public import Proofs.good_assignment_existence
public import Proofs.field_bilinear_bound
public import Proofs.field_bilinear_bound_2

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem full_sieve_construction.loc_product_form_transfer (hH : additive_combinatorics_sieve.Field.field_galois_approximation.uniform_nonempty_property L) (hR : main_independence_existence L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ threshold_n : ℕ, c₀ ≤ threshold_n → ∀ (scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework), x₀ ≤ tendsto_to_zero_transverse_tendsto.x →
      ∑ p ∈ R.min_as_double_indicator_sum, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p.1 * ∑ b, (R.L' p).galois_averaged_triple_sum (R.flat_coefficient_extraction p.1 p.2 b) ≤
        tendsto_to_zero_transverse_tendsto.D - R.r' * Real.log Q * tendsto_to_zero_transverse_tendsto.a₀ * ∑ b, weighted_integral_sum_spectral_character_approximation (Real.log tendsto_to_zero_transverse_tendsto.x) (tendsto_to_zero_transverse_tendsto.field_access b) +
          Real.log Q / 2 * tendsto_to_zero_transverse_tendsto.a₀ * (∑ ν : Fin tendsto_to_zero_transverse_tendsto.N, ∑ τ,
            ∫ u in (0 : ℝ)..Real.log tendsto_to_zero_transverse_tendsto.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) +
          tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.a₀ / (3 * Real.sqrt tendsto_to_zero_transverse_tendsto.x) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c1, hW⟩ := full_sieve_construction.feasible_set_def hH β₀ A a K₀ Q cH
  obtain ⟨c2, hG⟩ := full_sieve_construction.existence_of_good_assignment hH β₀ A a K₀ Q cH
  obtain ⟨matrix_divisibility_implies_subspace_preservation, hC⟩ := full_sieve_construction.field_bilinear_bound hH β₀ A a K₀ Q cH
  obtain ⟨four_element_fin_vector, hF⟩ := full_sieve_construction.lift_fiber_construction hH β₀ A a K₀ Q cH
  obtain ⟨linear_bound_coefficient, hN⟩ := full_sieve_construction.vanishing_and_norm_bounds (L := L) β₀ A a K₀ Q cH
  obtain ⟨main_result_9, hP⟩ := full_sieve_construction.main_sum_bound_spectral_character_approximation (L := L) β₀ A a K₀ Q cH
  refine ⟨max (max (max c1 c2) (max matrix_divisibility_implies_subspace_preservation four_element_fin_vector)) (max (max linear_bound_coefficient main_result_9) 1), fun threshold_n h_cubic_bound_9 scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B => ?_⟩
  simp only [max_le_iff] at h_cubic_bound_9
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨h5, reduction_coordinate_height_dichotomy⟩, h7⟩ := h_cubic_bound_9
  obtain ⟨x1, hx1⟩ := hW threshold_n h1 scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  obtain ⟨c0_prime_bound, hx2⟩ := hG threshold_n h2 scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  obtain ⟨n0_times_c0_cubed_bound, hx3⟩ := hC threshold_n h3 scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  obtain ⟨delta_le_v0_times_two_pow_T, h_x_le_shift⟩ := hF threshold_n h4 scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  obtain ⟨n_is_positive_choice_cardinality_bounds, h_pow_five⟩ := hN threshold_n h5 scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  obtain ⟨n_le_T_choice_cardinality_bounds_3, pow_le_pow_5⟩ := hP threshold_n reduction_coordinate_height_dichotomy scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  obtain ⟨bound_256C_h_le_C0_v0_2T, key_lemma_result⟩ := full_sieve_construction.sieve_sum_bound_quadratic (L := L) β₀ A a K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework c B
  obtain ⟨bound_512C_sq_le_C0, h_x_le_pow8⟩ := full_sieve_construction.sieve_log_bound (L := L) (dense_embedding_data.main_height_estimate_with_frobenius (L := L)).choose β₀ A a K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework c B
  refine ⟨max (max (max x1 c0_prime_bound) (max n0_times_c0_cubed_bound delta_le_v0_times_two_pow_T)) (max (max n_is_positive_choice_cardinality_bounds n_le_T_choice_cardinality_bounds_3) (max (max bound_256C_h_le_C0_v0_2T bound_512C_sq_le_C0) ((99 + 18 * Real.log Q) ^ 2))),
    fun tendsto_to_zero_transverse_tendsto R hx => ?_⟩
  simp only [max_le_iff] at hx
  obtain ⟨⟨⟨j_inv_variant_div, h_mem_support⟩, v_sub_eq_v_x, h_decomp_snd⟩, ⟨destructured_component_2, h_x6_split⟩, ⟨h_comp_x, h_neg_pow_eq_inv_pow⟩, h_decomp_result⟩ := hx
  obtain ⟨v, boolean_component_weight, coeff_eval_eq⟩ := hx2 tendsto_to_zero_transverse_tendsto R h_mem_support
  obtain ⟨X, full_theorem_hypotheses_bundle, h_encard_le⟩ := R.existence_of_pair_satisfying_property
  obtain ⟨alg_elem_in_bot_over_alg_closed, hgq⟩ := coeff_eval_eq X full_theorem_hypotheses_bundle h_encard_le
  obtain ⟨hcc, cq_ne_zero⟩ := hx3 tendsto_to_zero_transverse_tendsto R v_sub_eq_v_x v boolean_component_weight X full_theorem_hypotheses_bundle h_encard_le
  obtain ⟨hm1, exponential_inverse_for_level_two, m_ge_three, exp_inv_level_two, hn1, -⟩ := h_pow_five tendsto_to_zero_transverse_tendsto R destructured_component_2 X full_theorem_hypotheses_bundle h_encard_le
  obtain ⟨yp, y_coord, y2, ⟨hyp, norm_proj_bound, h_dist_bound_12⟩, ⟨hyA, h_norm_bound_12, h_coord_2⟩, ⟨hy2, h_y2_nonneg, dist_y2_bound⟩⟩ := hx1 tendsto_to_zero_transverse_tendsto R j_inv_variant_div X full_theorem_hypotheses_bundle h_encard_le
  exact large_sieve_inequality.large_sieve_inequality_2 tendsto_to_zero_transverse_tendsto R h7 h_decomp_result (h_x_le_pow8 tendsto_to_zero_transverse_tendsto R h_neg_pow_eq_inv_pow) (key_lemma_result tendsto_to_zero_transverse_tendsto R h_comp_x) R.prime_sum_equals_log_q R.fin_sum_equality
    v X full_theorem_hypotheses_bundle alg_elem_in_bot_over_alg_closed hgq hcc cq_ne_zero (h_x_le_shift tendsto_to_zero_transverse_tendsto R h_decomp_snd X full_theorem_hypotheses_bundle h_encard_le) hm1 exponential_inverse_for_level_two m_ge_three (exp_inv_level_two v boolean_component_weight) hn1 (pow_le_pow_5 tendsto_to_zero_transverse_tendsto R h_x6_split v boolean_component_weight X full_theorem_hypotheses_bundle h_encard_le)
    yp y_coord y2 hyp norm_proj_bound h_dist_bound_12 hyA h_norm_bound_12 h_coord_2 hy2 h_y2_nonneg dist_y2_bound

theorem full_sieve_construction.logarithmic_upper_bound_spectral_character_approximation {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B} {K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework : ℕ}
    (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework) (hlo : 1 ≤ tendsto_to_zero_transverse_tendsto.sc.lo) :
    Real.log tendsto_to_zero_transverse_tendsto.q - tendsto_to_zero_transverse_tendsto.sc.n * Real.log R.q₀ - 3 * Real.log tendsto_to_zero_transverse_tendsto.sc.lo - Real.log Q ≤ R.r' * Real.log Q := by
  have hQ : (0 : ℝ) < Q := by exact_mod_cast R.prime_q.pos
  have hq₀ : (0 : ℝ) < R.q₀ := by exact_mod_cast R.q0_prime.pos
  have h_lo_nonneg_2 : (0 : ℝ) < tendsto_to_zero_transverse_tendsto.sc.lo := by linarith
  have hq : (0 : ℝ) < tendsto_to_zero_transverse_tendsto.q := by
    haveI := tendsto_to_zero_transverse_tendsto.q_ne_zero_2
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have h1 := Real.log_le_log hq R.h_q_bound.le
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at h1
  push_cast at h1
  nlinarith [h1]

end spectral_character_approximation
