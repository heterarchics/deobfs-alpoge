import Proofs.schwarz_lemma_p_adic_core
import Auxiliary.auxiliary_degree_bound
import Proofs.weight_rename_bounds
import Proofs.witt_vector_filtration

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core

section section_main_3
open valuation_weight_filtration MvPolynomial
open scoped Polynomial

theorem hilbert_nullstellensatz_auxiliary_hilbert_nullstellensatz_core (l M : ℕ) : ∀ {σ α k : Type} [Field k] [Infinite k] {w rk : σ → ℕ}
    {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}, good_shift_structure w rk T →
    ∀ (P : MvPolynomial σ k) (N s : ℕ), P ≠ 0 → P ∈ supported k {v | rk v < l} → mv_polynomial_weight_bounded w N P →
      0 < s → N ≤ M * s → ∃ H : MvPolynomial σ k, H ≠ 0 ∧ mv_polynomial_weight_bounded w (recursive_bound l M) H ∧
        ∀ τ, principal_element_conditions rk τ → pairwise_orthogonality T τ → mv_polynomial_weight_lower_bound w s (τ P) → constantCoeff (τ H) = 0 := by
  induction l generalizing M with
  | zero =>
    intro σ α k _ _ w rk T hT P N s hP hl hN hs hM
    refine ⟨1, one_ne_zero, ?_, ?_⟩
    · simpa [recursive_bound] using mv_polynomial_weight_bounded.C (w := w) 0 (1 : k)
    · intro τ _ _ h
      exfalso
      have h0 : ({v | rk v < 0} : Set σ) = ∅ := by simp
      rw [h0, supported_empty, Algebra.mem_bot] at hl
      obtain ⟨c, rfl⟩ := hl
      rw [AlgHom.commutes] at h
      have hc : c ≠ 0 := by rintro rfl; simp at hP
      have := h 0 (by simp [mem_support_iff, hc])
      simp at this
      omega
  | succ l ih =>
    intro σ α k _ _ w rk T hT P N s hP hl hN hs hM
    obtain ⟨H, U, P₁, r, hH, split_factor, h_product_bound_3, split_witness, hmul⟩ := split w hP hN hs hM
    have hd : P₁ ∣ P := ⟨U, by rw [h_product_bound_3, mul_comm]⟩
    have hP₁ : P₁ ≠ 0 := by rintro rfl; simp at h_product_bound_3; exact hP h_product_bound_3
    have hN₁ := hN.congruent_mod_divisor hP hd
    have hl₁ := supported_of_dvd hl hP hd
    obtain ⟨Q, hPQ, h_sign_map, hQl, hQ⟩ := one_point_to_sign_map (t := (s - 1) / 2) hT hP₁ hN₁ hl₁
      (fun F a hF hFa => by have := hmul F a hF hFa; omega)
    have hs' : 0 < s - (s - 1) / 2 := by omega
    have hM' : N ≤ 2 * M * (s - (s - 1) / 2) := by
      calc N ≤ M * s := hM
        _ ≤ M * (2 * (s - (s - 1) / 2)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    obtain ⟨R, N', s', hR, radius_bound_2, h_s_eq_2, hs'', h_congruence_mm, h_final_bound_3⟩ :=
      elim hT.weight_positive hT.enumeration_index_injective hP₁ hPQ hl₁ hQl hN₁ h_sign_map hs' hM'
    obtain ⟨H', h_apply_11, ih_result_2, h_ih_result_7⟩ := ih (8 * (2 * M + 1) ^ 2) hT R N' s' hR radius_bound_2 h_s_eq_2 hs'' h_congruence_mm
    refine ⟨H * H', mul_ne_zero hH h_apply_11, ?_, fun τ ht hc h => ?_⟩
    · show mv_polynomial_weight_bounded w (2 * M + recursive_bound l (8 * (2 * M + 1) ^ 2)) (H * H')
      exact split_factor.mul ih_result_2
    rw [map_mul, map_mul]
    by_cases hU : constantCoeff (τ U) = 0
    · obtain ⟨G, hG⟩ := split_witness
      have : constantCoeff (τ H) ^ r = 0 := by
        rw [← map_pow, ← map_pow, hG, map_mul, map_mul, hU, zero_mul]
      rw [eq_zero_of_pow_eq_zero this, zero_mul]
    · rw [h_product_bound_3, map_mul] at h
      have h₁ := h.approx_le_of_scaled hU
      rw [h_ih_result_7 τ ht hc (h_final_bound_3 τ ht (h₁.mono (by omega)) (hQ τ hc s h₁)), mul_zero]

end section_main_3

section h_section_60
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)

theorem schwarz_lemma_p_adic_hilbert_nullstellensatz_core_3 (d n M : ℕ) : ∀ (p : ℕ) [Fact p.Prime], scaled_recursive_bound d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (N θ : ℝ) (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : Fin d => n),
      0 < θ → N ≤ M * θ → Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ scaled_recursive_bound d n M) → Q ∈ comap_submodule_graded_ideal_witt_constructions _ K (int_to_witt_vector p K ω) 1 θ) → Q = 0 := by
  intro p _ h_prime_2 K _ _ _ N θ Q hθ hN hQ hω
  have recursive_bound_lt_p : recursive_bound (n * d) M < p := h_prime_2
  by_contra h_log_height_nonneg_2
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ n / p := by positivity
  have h_family_bound : ⌊N * ((p : ℝ) ^ n / p)⌋₊ ≤ M * (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) := by
    refine Nat.floor_le_of_le ?_
    have h1 := (Nat.lt_floor_add_one (θ * ((p : ℝ) ^ n / p))).le
    calc N * ((p : ℝ) ^ n / p) ≤ M * θ * ((p : ℝ) ^ n / p) := mul_le_mul_of_nonneg_right hN hq
      _ = M * (θ * ((p : ℝ) ^ n / p)) := mul_assoc _ _ _
      _ ≤ _ := by
        push_cast
        exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg M)
  obtain ⟨H, hH, split_factor, h_weight_compat⟩ := hilbert_nullstellensatz_auxiliary_hilbert_nullstellensatz_core (n * d) M (valuation_weight_filtration.shift_is_frobenius_lift (p := p) (n := d) (k := K)) (rename paulson_type_abbreviation.smul_linear_map Q) _ _
    (fun h => h_log_height_nonneg_2 (rename_injective paulson_type_abbreviation.smul_linear_map paulson_type_abbreviation.injective_map_x (by simpa using h)))
    (paulson_type_abbreviation.rename_supported_degree_bound Q) (paulson_type_abbreviation.floor_bound_rename hQ) (Nat.succ_pos _) h_family_bound
  obtain ⟨H₀, rfl, total_coeff_degree⟩ := valuation_weight_filtration.mv_poly_rename_fin.N_eq_zero recursive_bound_lt_p split_factor
  refine hH ?_
  rw [paulson_type_abbreviation.schwartz_vanishing recursive_bound_lt_p total_coeff_degree fun ω h => ?_, map_zero]
  have h2 := h_weight_compat (valuation_weight_filtration.trans (int_to_witt_vector p K ω)) (valuation_weight_filtration.trans_is_ring_hom _) (valuation_weight_filtration.trans_is_additive_morphism _) (by
    rw [paulson_type_abbreviation.trans_rename_commute]
    exact paulson_type_abbreviation.theta_bound_rename hθ (hω ω h))
  rw [valuation_weight_filtration.constant_coeff_trans_eq_eval, valuation_weight_filtration.ev, aeval_rename] at h2
  simpa [Function.comp_def, has_deriv_at_coeff_zero_eq_z, aeval_eq_eval] using h2

theorem embed_inr_to_complex : main_rank_bound := by
  unfold main_rank_bound
  intro d n M p _ hp K _ _ _ ι _ _ dep Ξ e₀ T N θ θ' Q hn h_stabilizer_15 hθ hN hQ hω z
  refine mem_weighted_ideal_iff_coeff_vanishing.2 fun I hI => ?_
  have total_coeff_degree : D p K I Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 N := mem_closed_sublevel_iff.2 fun a ha =>
    (mem_closed_sublevel_iff.1 (mem_set_div_grade I hQ) a ha).trans (sub_le_self _ (weighted_sum_nonneg_graded_ideal_witt_constructions (fun _ => zero_le_one) I))
  have hind : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ scaled_recursive_bound d n M) →
      D p K I Q ∈ comap_submodule_graded_ideal_witt_constructions dep K (int_to_witt_vector p K fun l => eval ω (Ξ l)) 1 θ := fun ω h => mem_open_superlevel_iff.2 fun a ha => by
    have h1 := mem_open_superlevel_iff.1 (derivative_weighted_ideal_bound I (hω ω h)) a ha
    have h2 : degree_2 p (coefficients_small_mod_p T) a ≤ degree_2 p 1 a := valuation_ring_monotone_in_bound (fun l => by unfold coefficients_small_mod_p; split_ifs <;> simp) a
    linarith
  have h0 := schwarz_lemma_p_adic_hilbert_nullstellensatz_core_3 d n M p hp K _ θ _ hθ hN (paulson_type_abbreviation.ev_filtration_bound hn h_stabilizer_15 total_coeff_degree)
    fun ω h => paulson_type_abbreviation.ev_ball_membership hn ω (hind ω h)
  rw [← paulson_type_abbreviation.ev_compose_integer_eval hn z, h0, map_zero]

end h_section_60

end bounded_height_framework.hilbert_nullstellensatz_core
