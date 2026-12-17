module
public import Proofs.capped_ratio_sequences
public import Proofs.cone_sequence_energy
public import Proofs.cone_defect_estimates
public import Proofs.truncated_integral_definitions

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.sequence_construction_and_weighted_identities
open Cone

variable {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}

private theorem index_lower_bound_langlands_T_sequence_bounds (h : hypothesis_bundle_sequence_construction_and_weighted_identities t lam e S k i₀ n om) : i₀ + 3 ≤ n := by
  have h1 := h.h_threshold_2
  have h2 : 0 < 1 / (2 * e) := by have := h.chain_edge_lengths_positive; positivity
  have h3 : (i₀ : ℝ) + 3 ≤ n := by linarith
  exact_mod_cast h3

private theorem coefficient_a_prime_nonneg {e al real_to_complex : ℝ} {ω : ℕ → ℝ} {n i₀ : ℕ} (H : langlands_T_sequence_bounds.lie_submodule_congruence_data e al real_to_complex ω n i₀) (j : ℕ) :
    0 ≤ langlands_T_sequence_bounds.a' e al real_to_complex ω n j := by
  unfold langlands_T_sequence_bounds.a'
  have h1 := H.omega_nonneg j
  have h2 := (langlands_T_sequence_bounds.q_p_chain_of_inequalities H j).1
  linarith

private theorem coefficient_c_prime_nonneg {e al real_to_complex : ℝ} {ω : ℕ → ℝ} {n i₀ : ℕ} (H : langlands_T_sequence_bounds.lie_submodule_congruence_data e al real_to_complex ω n i₀) (j : ℕ) :
    0 ≤ langlands_T_sequence_bounds.c' e al real_to_complex ω n j := by
  unfold langlands_T_sequence_bounds.c'
  have h1 := H.omega_nonneg j
  have h2 := (langlands_T_sequence_bounds.q_p_chain_of_inequalities H j).1
  have h3 := (langlands_T_sequence_bounds.q_p_chain_of_inequalities H j).2.1
  linarith

private theorem to_nnreal_shift_half {x : ℝ} (hx : 1 / 2 ≤ x) : x.toNNReal = (x - 1 / 2).toNNReal + 1 / 2 := by
  apply NNReal.eq
  have h0 : 0 ≤ x - 1 / 2 := by linarith
  simp only [NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, Real.coe_toNNReal _ h0,
    Real.coe_toNNReal _ (by linarith : (0 : ℝ) ≤ x)]
  ring

private theorem min_to_nnreal_shift_half {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hx : 1 / 2 ≤ min A ((A + C) / 2)) :
    min A.toNNReal ((A.toNNReal + C.toNNReal) / 2) = (min A ((A + C) / 2) - 1 / 2).toNNReal + 1 / 2 := by
  apply NNReal.eq
  have h0 : 0 ≤ min A ((A + C) / 2) - 1 / 2 := by linarith
  simp only [NNReal.coe_min, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    Real.coe_toNNReal _ hA, Real.coe_toNNReal _ hC, Real.coe_toNNReal _ h0]
  ring

private theorem max_to_nnreal_shift_half {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hx : 1 / 2 ≤ max C ((A + C) / 2)) :
    max C.toNNReal ((A.toNNReal + C.toNNReal) / 2) = (max C ((A + C) / 2) - 1 / 2).toNNReal + 1 / 2 := by
  apply NNReal.eq
  have h0 : 0 ≤ max C ((A + C) / 2) - 1 / 2 := by linarith
  simp only [NNReal.coe_max, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    Real.coe_toNNReal _ hA, Real.coe_toNNReal _ hC, Real.coe_toNNReal _ h0]
  ring

private theorem scale_max_expression {k t lam μ a b : ℝ} (ht : 0 < t) (is_homogeneous_2 : lam = k * t) (h_lam_nonneg : 0 < lam) :
    max (k * (2 * min (t * a - t * b) μ - (t * a - t * b)) - 2 * μ) 0 =
      lam * max (2 * min (a - b) (μ / t) - (a - b) - 2 * (μ / lam)) 0 := by
  have h1 : min (t * a - t * b) μ = t * min (a - b) (μ / t) := by
    rw [mul_min_of_nonneg _ _ ht.le]
    congr 1
    · ring
    · field_simp
  have theorem_implies : k * t ≠ 0 := by rw [← is_homogeneous_2]; exact h_lam_nonneg.ne'
  rw [h1, mul_max_of_nonneg _ _ h_lam_nonneg.le, mul_zero]
  congr 1
  have transition_matrix_existence : k ≠ 0 := left_ne_zero_of_mul theorem_implies
  have height_of_finite_family_nonneg : t ≠ 0 := ht.ne'
  rw [is_homogeneous_2]
  field_simp

theorem cone_decomposition_zmod_shear_convolutions_2 (h : hypothesis_bundle_sequence_construction_and_weighted_identities t lam e S k i₀ n om) (i : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    cone_lower_sequence (truncated_a_prime t lam e om n) (recurrence_seq t lam e om n) i μ = shifted_by_half_sequence_construction_and_weighted_identities_2 t lam e om n i μ + extract_fin_option (n + 1) Set.univ i μ / 2 := by
  have H := holds_sequence_construction_and_weighted_identities h hμ
  have hn := index_lower_bound_langlands_T_sequence_bounds h
  cases i with
  | zero =>
    have h1 := (langlands_T_sequence_bounds.sequence_bounds_and_monotonicity H 0 (by omega)).1
    simp only [cone_lower_sequence, truncated_a_prime, shifted_by_half_sequence_construction_and_weighted_identities_2, approx_star, ite_eq_left hμ, ite_eq_left (Nat.zero_le n), ite_eq_left (show 0 < n by omega), extract_fin_option,
      ite_eq_left (show 0 < n + 1 by omega), Set.indicator_univ, Pi.one_apply]
    have e0 : langlands_T_sequence_bounds.left_endpoint e (property_z_monotone_in_R t μ) (real_to_complex lam μ) (cast_om_to_real om μ) n 0 = langlands_T_sequence_bounds.a' e (property_z_monotone_in_R t μ) (real_to_complex lam μ) (cast_om_to_real om μ) n 0 := rfl
    rw [e0] at h1 ⊢
    exact to_nnreal_shift_half h1
  | succ m =>
    have e1 : langlands_T_sequence_bounds.left_endpoint e (property_z_monotone_in_R t μ) (real_to_complex lam μ) (cast_om_to_real om μ) n (m + 1) =
        min (langlands_T_sequence_bounds.a' e (property_z_monotone_in_R t μ) (real_to_complex lam μ) (cast_om_to_real om μ) n (m + 1))
          ((langlands_T_sequence_bounds.a' e (property_z_monotone_in_R t μ) (real_to_complex lam μ) (cast_om_to_real om μ) n (m + 1) + langlands_T_sequence_bounds.c' e (property_z_monotone_in_R t μ) (real_to_complex lam μ) (cast_om_to_real om μ) n m) / 2) :=
      rfl
    rcases lt_trichotomy (m + 1) n with hm | hm | hm
    · have h1 := (langlands_T_sequence_bounds.sequence_bounds_and_monotonicity H (m + 1) hm).1
      simp only [cone_lower_sequence, truncated_a_prime, shifted_by_half_sequence_construction_and_weighted_identities_2, recurrence_seq, approx_star, ite_eq_left hμ, ite_eq_left hm.le, ite_eq_left hm, ite_eq_left (show m < n by omega), extract_fin_option,
        ite_eq_left (show m + 1 < n + 1 by omega), Set.indicator_univ, Pi.one_apply]
      rw [e1] at h1 ⊢
      exact min_to_nnreal_shift_half (coefficient_a_prime_nonneg H _) (coefficient_c_prime_nonneg H _) h1
    · have h1 : langlands_T_sequence_bounds.left_endpoint e (property_z_monotone_in_R t μ) (real_to_complex lam μ) (cast_om_to_real om μ) n (m + 1) = 1 / 2 := by
        rw [hm]; exact langlands_T_sequence_bounds.sequence_terminal_value H
      rw [e1] at h1
      simp only [cone_lower_sequence, truncated_a_prime, shifted_by_half_sequence_construction_and_weighted_identities_2, recurrence_seq, approx_star, ite_eq_left hμ, ite_eq_left hm.le, ite_eq_right (show ¬ m + 1 < n by omega),
        ite_eq_left (show m < n by omega), extract_fin_option, ite_eq_left (show m + 1 < n + 1 by omega), Set.indicator_univ,
        Pi.one_apply, Real.toNNReal_zero, zero_add]
      rw [min_to_nnreal_shift_half (coefficient_a_prime_nonneg H _) (coefficient_c_prime_nonneg H _) h1.ge, h1]
      simp
    · simp only [cone_lower_sequence, truncated_a_prime, shifted_by_half_sequence_construction_and_weighted_identities_2, approx_star, ite_eq_left hμ, ite_eq_right (show ¬ m + 1 ≤ n by omega),
        ite_eq_right (show ¬ m + 1 < n by omega), extract_fin_option, ite_eq_right (show ¬ m + 1 < n + 1 by omega), Real.toNNReal_zero,
        Pi.zero_apply]
      simp

theorem cone_decomposition_zmod_shear_convolutions_3 (h : hypothesis_bundle_sequence_construction_and_weighted_identities t lam e S k i₀ n om) (i : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    cone_upper_sequence (truncated_a_prime t lam e om n) (recurrence_seq t lam e om n) i μ = shifted_by_half_sequence_construction_and_weighted_identities_3 t lam e om n i μ + extract_fin_option n Set.univ i μ / 2 := by
  have H := holds_sequence_construction_and_weighted_identities h hμ
  by_cases hi : i < n
  · have h1 := (langlands_T_sequence_bounds.sequence_bounds_and_monotonicity H i hi).2.1
    simp only [cone_upper_sequence, truncated_a_prime, recurrence_seq, shifted_by_half_sequence_construction_and_weighted_identities_3, approx_star, ite_eq_left hμ, ite_eq_left hi, ite_eq_left (show i + 1 ≤ n by omega), extract_fin_option,
      Set.indicator_univ, Pi.one_apply]
    have e1 : langlands_T_sequence_bounds.max_of_equivariance_maps e (property_z_monotone_in_R t μ) (real_to_complex lam μ) (cast_om_to_real om μ) n i =
        max (langlands_T_sequence_bounds.c' e (property_z_monotone_in_R t μ) (real_to_complex lam μ) (cast_om_to_real om μ) n i)
          ((langlands_T_sequence_bounds.a' e (property_z_monotone_in_R t μ) (real_to_complex lam μ) (cast_om_to_real om μ) n (i + 1) + langlands_T_sequence_bounds.c' e (property_z_monotone_in_R t μ) (real_to_complex lam μ) (cast_om_to_real om μ) n i) / 2) :=
      rfl
    rw [e1] at h1 ⊢
    exact max_to_nnreal_shift_half (coefficient_a_prime_nonneg H _) (coefficient_c_prime_nonneg H _) h1
  · simp only [cone_upper_sequence, truncated_a_prime, recurrence_seq, shifted_by_half_sequence_construction_and_weighted_identities_3, approx_star, ite_eq_left hμ, ite_eq_right hi, ite_eq_right (show ¬ i + 1 ≤ n by omega), extract_fin_option,
      Real.toNNReal_zero, Pi.zero_apply]
    simp

private theorem nnreal_subtraction_identity {x e y : ℝ} (he : 0 ≤ e) (hx : 1 / 2 ≤ x) (hy : max (x - langlands_T_sequence_bounds.coefficient_true_branch e) 0 = y) :
    (x - 1 / 2).toNNReal - e.toNNReal = y.toNNReal := by
  apply NNReal.eq
  rw [NNReal.coe_sub_def, Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ he, ← hy,
    Real.coe_toNNReal _ (le_max_right _ _)]
  unfold langlands_T_sequence_bounds.coefficient_true_branch
  congr 1
  ring

theorem shifted_sequence_toNNReal_decomposition (h : hypothesis_bundle_sequence_construction_and_weighted_identities t lam e S k i₀ n om) (i : ℕ) (μ : ℝ) :
    shifted_by_half_sequence_construction_and_weighted_identities_2 t lam e om n i μ - e.toNNReal = w_sequence t lam e om n i μ ∧
      shifted_by_half_sequence_construction_and_weighted_identities_3 t lam e om n i μ - e.toNNReal = sequence_x t lam e om n i μ := by
  by_cases hμ : 0 < μ
  · have H := holds_sequence_construction_and_weighted_identities h hμ
    by_cases hi : i < n
    · have hp := langlands_T_sequence_bounds.max_difference_identification H i hi
      have h1 := langlands_T_sequence_bounds.sequence_bounds_and_monotonicity H i hi
      simp only [shifted_by_half_sequence_construction_and_weighted_identities_2, shifted_by_half_sequence_construction_and_weighted_identities_3, w_sequence, sequence_x, approx_star, ite_eq_left hμ, ite_eq_left hi]
      exact ⟨nnreal_subtraction_identity h.chain_edge_lengths_positive.le h1.1 hp.1, nnreal_subtraction_identity h.chain_edge_lengths_positive.le h1.2.1 hp.2⟩
    · have hs := for_pS_and_helpers h
      rw [congrFun (hs.2.2.1.2.2.2 i (not_lt.1 hi)) μ, congrFun (hs.2.2.2.2.2.2 i (not_lt.1 hi)) μ]
      simp [shifted_by_half_sequence_construction_and_weighted_identities_2, shifted_by_half_sequence_construction_and_weighted_identities_3, approx_star, hμ, hi]
  · simp [shifted_by_half_sequence_construction_and_weighted_identities_2, shifted_by_half_sequence_construction_and_weighted_identities_3, w_sequence, sequence_x, approx_star, hμ]

theorem interlacing_bounds (h : hypothesis_bundle_sequence_construction_and_weighted_identities t lam e S k i₀ n om) (i : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    (q_sequence t lam e om n i μ ≤ pS t lam e om n i μ ∧ pS t lam e om n (i + 1) μ ≤ q_sequence t lam e om n i μ) ∧
    (sequence_x t lam e om n i μ ≤ w_sequence t lam e om n i μ ∧ w_sequence t lam e om n (i + 1) μ ≤ sequence_x t lam e om n i μ) ∧
    (shifted_by_half_sequence_construction_and_weighted_identities_3 t lam e om n i μ ≤ shifted_by_half_sequence_construction_and_weighted_identities_2 t lam e om n i μ ∧ shifted_by_half_sequence_construction_and_weighted_identities_2 t lam e om n (i + 1) μ ≤ shifted_by_half_sequence_construction_and_weighted_identities_3 t lam e om n i μ) ∧
    (additive_combinatorics_sieve.error_bound_no_gamma e om i μ ≤ additive_combinatorics_sieve.scaled_error_bound_gamma (adjusted_difference t lam) e om i μ ∧
      additive_combinatorics_sieve.scaled_error_bound_gamma (adjusted_difference t lam) e om (i + 1) μ ≤ additive_combinatorics_sieve.error_bound_no_gamma e om i μ) := by
  have H := holds_sequence_construction_and_weighted_identities h hμ
  have hu : shifted_by_half_sequence_construction_and_weighted_identities_3 t lam e om n i μ ≤ shifted_by_half_sequence_construction_and_weighted_identities_2 t lam e om n i μ ∧
      shifted_by_half_sequence_construction_and_weighted_identities_2 t lam e om n (i + 1) μ ≤ shifted_by_half_sequence_construction_and_weighted_identities_3 t lam e om n i μ := by
    have hs := for_shifted_and_truncated h
    by_cases hi : i < n
    · have h1 := langlands_T_sequence_bounds.sequence_bounds_and_monotonicity H i hi
      have c0 := (pS_and_helpers_equal_reference_quantities h hμ i).2.2.1 hi
      refine ⟨?_, ?_⟩
      · rw [← NNReal.coe_le_coe, c0.2.2.1, c0.2.2.2.1]
        linarith [h1.2.2.1]
      · by_cases hi1 : i + 1 < n
        · have c1 := (pS_and_helpers_equal_reference_quantities h hμ (i + 1)).2.2.1 hi1
          rw [← NNReal.coe_le_coe, c1.2.2.1, c0.2.2.2.1]
          linarith [h1.2.2.2]
        · rw [congrFun (hs.1.2.2.2 (i + 1) (not_lt.1 hi1)) μ]
          exact zero_le
    · rw [congrFun (hs.1.2.2.2 i (not_lt.1 hi)) μ, congrFun (hs.2.1.2.2.2 i (not_lt.1 hi)) μ,
        congrFun (hs.1.2.2.2 (i + 1) (by omega)) μ]
      exact ⟨le_rfl, le_rfl⟩
  have hx := shifted_sequence_toNNReal_decomposition h i μ
  have hx1 := shifted_sequence_toNNReal_decomposition h (i + 1) μ
  refine ⟨?_, ?_, hu, ?_⟩
  · have c0 := pS_and_helpers_equal_reference_quantities h hμ i
    have c1 := pS_and_helpers_equal_reference_quantities h hμ (i + 1)
    have hq := langlands_T_sequence_bounds.q_p_chain_of_inequalities H i
    refine ⟨?_, ?_⟩
    · rw [← NNReal.coe_le_coe, c0.1, c0.2.1]
      exact hq.2.1
    · rw [← NNReal.coe_le_coe, c1.1, c0.2.1]
      exact hq.2.2.2
  · rw [← hx.1, ← hx.2, ← hx1.1]
    exact ⟨tsub_le_tsub_right hu.1 _, tsub_le_tsub_right hu.2 _⟩
  · have hb := langlands_T_sequence_bounds.sandwiches H i
    have c0 := pairwise_reduction_identity t lam e om i μ
    have c1 := pairwise_reduction_identity t lam e om (i + 1) μ
    refine ⟨?_, ?_⟩
    · rw [← NNReal.coe_le_coe, c0.1, c0.2]
      exact hb.1
    · rw [← NNReal.coe_le_coe, c1.1, c0.2]
      exact hb.2

theorem finset_weighted_sum_identity {p : ℕ} [Fact p.Prime] (hw : prime_interval_and_condition_prop) (h : hypothesis_bundle_sequence_construction_and_weighted_identities t lam e S k i₀ n om)
    (N : Finset (OnePoint (ZMod p))) (hN : N.card = k) (m : ℕ) (hm : m < n) {μ : ℝ} (hμ : μ ∈ entropy_decomposition_determinant.module_map_teichmuller.support_interval p) :
    cone_defect_term N (fun _ i μ => t.toNNReal * w_sequence t lam e om n i μ - t.toNNReal * sequence_x t lam e om n i μ) m μ =
      measurable_bounded_integrals.scaled_combination_measurable_bounded_integrals t lam e om n m μ := by
  have hμ0 : 0 < μ := by
    rw [hw.1 p] at hμ
    exact lt_trans one_pos hμ.1
  have H := holds_sequence_construction_and_weighted_identities h hμ0
  have hc := pS_and_helpers_equal_reference_quantities h hμ0 m
  have hx := (hc.2.2.1 hm).1
  have hy := (hc.2.2.1 hm).2.1
  have hb := pairwise_reduction_identity t lam e om m μ
  have hI := interlacing_bounds h m hμ0
  have ht := h.good_state_pos
  have is_homogeneous_2 : 0 < lam := by
    rw [h.log_sum_expansion]
    have hk : (1 : ℝ) ≤ k := by exact_mod_cast h.k_pos
    positivity
  have implies_hecke_eigenvec_and_sl2_triple_3 : property_z_monotone_in_R t μ = min 1 (μ / t) := by simp [property_z_monotone_in_R, capped_ratio, max_eq_left hμ0.le]
  have hph : real_to_complex lam μ = μ / lam := by simp [real_to_complex, uncapped_ratio, max_eq_left hμ0.le]
  have sieve_nonzero_cond := langlands_T_sequence_bounds.truncated_expression_identity H m hm (div_nonneg hμ0.le ht.le) implies_hecke_eigenvec_and_sl2_triple_3.symm
  unfold langlands_T_sequence_bounds.d at sieve_nonzero_cond
  have hD : ((t.toNNReal * w_sequence t lam e om n m μ - t.toNNReal * sequence_x t lam e om n m μ : ℝ≥0) : ℝ) =
      t * langlands_T_sequence_bounds.combined_left_adjustment e (property_z_monotone_in_R t μ) (real_to_complex lam μ) (cast_om_to_real om μ) n m - t * langlands_T_sequence_bounds.combined_right_adjustment e (property_z_monotone_in_R t μ) (real_to_complex lam μ) (cast_om_to_real om μ) n m := by
    rw [NNReal.coe_sub (by gcongr; exact hI.2.1.1), NNReal.coe_mul, NNReal.coe_mul, Real.coe_toNNReal _ ht.le,
      hx, hy]
  have hR : ((pS t lam e om n m μ - q_sequence t lam e om n m μ + additive_combinatorics_sieve.scaled_error_bound_gamma (adjusted_difference t lam) e om m μ -
      additive_combinatorics_sieve.error_bound_no_gamma e om m μ : ℝ≥0) : ℝ) = langlands_T_sequence_bounds.delta_i e (property_z_monotone_in_R t μ) (real_to_complex lam μ) (cast_om_to_real om μ) m +
        langlands_T_sequence_bounds.left_gap_positive_part_langlands_T_sequence_bounds e (property_z_monotone_in_R t μ) (real_to_complex lam μ) (cast_om_to_real om μ) m - langlands_T_sequence_bounds.right_gap_positive_part_langlands_T_sequence_bounds e (cast_om_to_real om μ) m := by
    rw [NNReal.coe_sub (le_trans hI.2.2.2.1 le_add_self), NNReal.coe_add, NNReal.coe_sub hI.1.1, hc.1, hc.2.1,
      hb.1, hb.2]
    unfold langlands_T_sequence_bounds.p
    ring
  apply NNReal.eq
  simp only [cone_defect_term, measurable_bounded_integrals.scaled_combination_measurable_bounded_integrals, measurable_bounded_integrals.difference_term, measurable_bounded_integrals.composition_measurable_bounded_integrals, measurable_bounded_integrals.base_error_term]
  rw [Finset.sum_const, hN, nsmul_eq_mul, Real.coe_toNNReal', NNReal.coe_mul, Real.coe_toNNReal _ is_homogeneous_2.le, hR, hD,
    scale_max_expression ht h.log_sum_expansion is_homogeneous_2, ← hph, sieve_nonzero_cond]

end additive_combinatorics_sieve.sequence_construction_and_weighted_identities
