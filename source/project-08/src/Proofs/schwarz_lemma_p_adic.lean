import Proofs.schwarz_lemma_p_adic_core
import Auxiliary.nullstellensatz_degree_bound
import Proofs.witt_vector_embedding_bounds
import Proofs.witt_filtration_frobenius

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core

section section_main
open valuation_weight_filtration MvPolynomial
open scoped Polynomial

theorem hilbert_nullstellensatz_auxiliary_hilbert_nullstellensatz_core (l M : ℕ) : ∀ {σ α k : Type} [Field k] [Infinite k] {w rk : σ → ℕ}
    {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}, good_shift_structure w rk T →
    ∀ (P : MvPolynomial σ k) (N s : ℕ), P ≠ 0 → P ∈ supported k {v | rk v < l} → mv_polynomial_weight_bounded w N P →
      0 < s → N ≤ M * s → ∃ H : MvPolynomial σ k, H ≠ 0 ∧ mv_polynomial_weight_bounded w (recursive_bound l M) H ∧
        ∀ τ, derivation_on_polynomial_ring rk τ → pairwise_orthogonality T τ → mv_polynomial_weight_lower_bound w s (τ P) → constantCoeff (τ H) = 0 := by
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
    obtain ⟨H, U, P₁, r, hH, split_factor, h_product_bound_4, split_witness, hmul⟩ := split w hP hN hs hM
    have hd : P₁ ∣ P := ⟨U, by rw [h_product_bound_4, mul_comm]⟩
    have hP₁ : P₁ ≠ 0 := by rintro rfl; simp at h_product_bound_4; exact hP h_product_bound_4
    have hN₁ := hN.weighted_degree_le_of_dvd_valuation_weight_filtration_2 hP hd
    have hl₁ := supported_mem_of_dvd hl hP hd
    obtain ⟨Q, hPQ, h_sign_map, hQl, hQ⟩ := one_point_to_sign_map (t := (s - 1) / 2) hT hP₁ hN₁ hl₁
      (fun F a hF hFa => by have := hmul F a hF hFa; omega)
    have hs' : 0 < s - (s - 1) / 2 := by omega
    have hM' : N ≤ 2 * M * (s - (s - 1) / 2) := by
      calc N ≤ M * s := hM
        _ ≤ M * (2 * (s - (s - 1) / 2)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    obtain ⟨R, N', s', hR, radius_bound_2, h_s_eq, hs'', h_congruence_mm, h_final_bound_2⟩ :=
      elim hT.weight_positive hT.rank_injective_circuit_complexity_encoding hP₁ hPQ hl₁ hQl hN₁ h_sign_map hs' hM'
    obtain ⟨H', h_apply_9, ih_result, h_ih_result_4⟩ := ih (8 * (2 * M + 1) ^ 2) hT R N' s' hR radius_bound_2 h_s_eq hs'' h_congruence_mm
    refine ⟨H * H', mul_ne_zero hH h_apply_9, ?_, fun τ ht hc h => ?_⟩
    · show mv_polynomial_weight_bounded w (2 * M + recursive_bound l (8 * (2 * M + 1) ^ 2)) (H * H')
      exact split_factor.mul ih_result
    rw [map_mul, map_mul]
    by_cases hU : constantCoeff (τ U) = 0
    · obtain ⟨G, hG⟩ := split_witness
      have : constantCoeff (τ H) ^ r = 0 := by
        rw [← map_pow, ← map_pow, hG, map_mul, map_mul, hU, zero_mul]
      rw [eq_zero_of_pow_eq_zero this, zero_mul]
    · rw [h_product_bound_4, map_mul] at h
      have h₁ := h.almost_leq_of_scaled hU
      rw [h_ih_result_4 τ ht hc (h_final_bound_2 τ ht (h₁.mono (by omega)) (hQ τ hc s h₁)), mul_zero]

end section_main

section h_section_19
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)

theorem schwarz_lemma_p_adic_hilbert_nullstellensatz_core_3 (d n M : ℕ) : ∀ (p : ℕ) [Fact p.Prime], scaled_recursive_bound d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (N θ : ℝ) (Q : computable_with_exp_bound K fun _ : Fin d => n),
      0 < θ → N ≤ M * θ → Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ scaled_recursive_bound d n M) → Q ∈ comap_submodule_graded_ideal_witt_constructions _ K (int_to_witt_vector p K ω) 1 θ) → Q = 0 := by
  intro p _ h_prime_2 K _ _ _ N θ Q hθ hN hQ hω
  have recursive_bound_lt_p : recursive_bound (n * d) M < p := h_prime_2
  by_contra h_log_height_nonneg
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ n / p := by positivity
  have h_family_bound : ⌊N * ((p : ℝ) ^ n / p)⌋₊ ≤ M * (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) := by
    refine Nat.floor_le_of_le ?_
    have h1 := (Nat.lt_floor_add_one (θ * ((p : ℝ) ^ n / p))).le
    calc N * ((p : ℝ) ^ n / p) ≤ M * θ * ((p : ℝ) ^ n / p) := mul_le_mul_of_nonneg_right hN hq
      _ = M * (θ * ((p : ℝ) ^ n / p)) := mul_assoc _ _ _
      _ ≤ _ := by
        push_cast
        exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg M)
  obtain ⟨H, hH, split_factor, h_weight_compat⟩ := hilbert_nullstellensatz_auxiliary_hilbert_nullstellensatz_core (n * d) M (valuation_weight_filtration.shift_weight_compatibility (p := p) (n := d) (k := K)) (rename frobenius_twist_weight_rename.twisted_sum_map Q) _ _
    (fun h => h_log_height_nonneg (rename_injective frobenius_twist_weight_rename.twisted_sum_map frobenius_twist_weight_rename.embed_fin_d_to_V_injective (by simpa using h)))
    (frobenius_twist_weight_rename.rename_degree_bound Q) (frobenius_twist_weight_rename.rename_preserves_weight_bound hQ) (Nat.succ_pos _) h_family_bound
  obtain ⟨H₀, rfl, total_coeff_degree⟩ := valuation_weight_filtration.mv_poly_rename_fin.mv_poly_rename_to_fin recursive_bound_lt_p split_factor
  refine hH ?_
  rw [frobenius_twist_weight_rename.multivariate_polynomial_vanishing_on_grid recursive_bound_lt_p total_coeff_degree fun ω h => ?_, map_zero]
  have h2 := h_weight_compat (valuation_weight_filtration.trans (int_to_witt_vector p K ω)) (valuation_weight_filtration.trans_satisfies_property _) (valuation_weight_filtration.trans_is_shift_compatible _) (by
    rw [frobenius_twist_weight_rename.trans_rename_commutes]
    exact frobenius_twist_weight_rename.rename_in_supported_set_strict_bound hθ (hω ω h))
  rw [valuation_weight_filtration.constant_coeff_eq_eval, valuation_weight_filtration.ev, aeval_rename] at h2
  simpa [Function.comp_def, teichmuller_coeff_zero_graded_ideal_witt_constructions, aeval_eq_eval] using h2

theorem coeff_succ_of_x_sq_minus_x_times_q_identity : galois_ring_of_integers := by
  unfold galois_ring_of_integers
  intro d n M p _ hp K _ _ _ ι _ _ dep Ξ e₀ T N θ θ' Q hn h_stabilizer_3 hθ hN hQ hω z
  refine ideal_membership_iff_vanishing_derivatives.2 fun I hI => ?_
  have total_coeff_degree : D p K I Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 N := mem_closed_sublevel_iff.2 fun a ha =>
    (mem_closed_sublevel_iff.1 (derivative_mem_valuation_set_graded_ideal_witt_constructions_2 I hQ) a ha).trans (sub_le_self _ (weighted_sum_nonneg_graded_ideal_witt_constructions (fun _ => zero_le_one) I))
  have hind : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ scaled_recursive_bound d n M) →
      D p K I Q ∈ comap_submodule_graded_ideal_witt_constructions dep K (int_to_witt_vector p K fun l => eval ω (Ξ l)) 1 θ := fun ω h => mem_open_superlevel_iff.2 fun a ha => by
    have h1 := mem_open_superlevel_iff.1 (derivative_reduces_weight I (hω ω h)) a ha
    have h2 : dual_vector_sum_formula p (indicator_function_graded_ideal_witt_constructions T) a ≤ dual_vector_sum_formula p 1 a := weighted_sum_monotone_in_weights (fun l => by unfold indicator_function_graded_ideal_witt_constructions; split_ifs <;> simp) a
    linarith
  have h0 := schwarz_lemma_p_adic_hilbert_nullstellensatz_core_3 d n M p hp K _ θ _ hθ hN (frobenius_twist_weight_rename.evaluation_filtration_bound_frobenius_twist_weight_rename hn h_stabilizer_3 total_coeff_degree)
    fun ω h => frobenius_twist_weight_rename.eval_preserves_membership_under_dep_bound hn ω (hind ω h)
  rw [← frobenius_twist_weight_rename.ev_of_frobenius_twist hn z, h0, map_zero]

end h_section_19

end bounded_height_framework.hilbert_nullstellensatz_core
