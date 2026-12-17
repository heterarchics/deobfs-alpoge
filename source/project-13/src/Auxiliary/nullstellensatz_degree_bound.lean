module
public import Auxiliary.weighted_degree_decomposition
public import Auxiliary.weighted_degree_filtration
public import Auxiliary.weighted_taylor_elimination

@[expose] public section

noncomputable section
namespace valuation_weight_filtration
open MvPolynomial
open scoped Polynomial ENNReal

theorem hilbert_nullstellensatz_degree_bound (l M : ℕ) : ∃ D : ℕ, ∀ {σ α k : Type} [Field k] [Infinite k] {w rk : σ → ℕ}
    {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}, good_shift_structure w rk T →
    ∀ (P : MvPolynomial σ k) (N s : ℕ), P ≠ 0 → P ∈ supported k {v | rk v < l} → mv_polynomial_weight_bounded w N P →
      0 < s → N ≤ M * s → ∃ H : MvPolynomial σ k, H ≠ 0 ∧ mv_polynomial_weight_bounded w D H ∧
        ∀ τ, derivation_on_polynomial_ring rk τ → pairwise_orthogonality T τ → mv_polynomial_weight_lower_bound w s (τ P) → constantCoeff (τ H) = 0 := by
  induction l generalizing M with
  | zero =>
    refine ⟨0, fun {σ α k} _ _ {w rk T} hT P N s hP hl hN hs hM => ⟨1, one_ne_zero, ?_, ?_⟩⟩
    · simpa using mv_polynomial_weight_bounded.C (w := w) 0 (1 : k)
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
    obtain ⟨D, hD⟩ := ih (8 * (2 * M + 1) ^ 2)
    refine ⟨2 * M + D, fun {σ α k} _ _ {w rk T} hT P N s hP hl hN hs hM => ?_⟩
    obtain ⟨H, U, P₁, r, hH, split_factor, h_product_bound_2, split_witness, hmul⟩ := split w hP hN hs hM
    have hd : P₁ ∣ P := ⟨U, by rw [h_product_bound_2, mul_comm]⟩
    have hP₁ : P₁ ≠ 0 := by rintro rfl; simp at h_product_bound_2; exact hP h_product_bound_2
    have hN₁ := hN.weighted_degree_le_of_dvd_valuation_weight_filtration_2 hP hd
    have hl₁ := supported_mem_of_dvd hl hP hd
    obtain ⟨Q, hPQ, h_sign_map, hQl, hQ⟩ := one_point_to_sign_map (t := (s - 1) / 2) hT hP₁ hN₁ hl₁
      (fun F a hF hFa => by have := hmul F a hF hFa; omega)
    have hs' : 0 < s - (s - 1) / 2 := by omega
    have hM' : N ≤ 2 * M * (s - (s - 1) / 2) := by
      calc N ≤ M * s := hM
        _ ≤ M * (2 * (s - (s - 1) / 2)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    obtain ⟨R, N', s', hR, radius_bound_2, h_s_eq_2, hs'', h_congruence_mm, h_final_bound_2⟩ :=
      elim hT.weight_positive hT.rank_injective_circuit_complexity_encoding hP₁ hPQ hl₁ hQl hN₁ h_sign_map hs' hM'
    obtain ⟨H', h_apply_2, ih_result, h_ih_result_3⟩ := hD hT R N' s' hR radius_bound_2 h_s_eq_2 hs'' h_congruence_mm
    refine ⟨H * H', mul_ne_zero hH h_apply_2, split_factor.mul ih_result, fun τ ht hc h => ?_⟩
    rw [map_mul, map_mul]
    by_cases hU : constantCoeff (τ U) = 0
    · obtain ⟨G, hG⟩ := split_witness
      have : constantCoeff (τ H) ^ r = 0 := by
        rw [← map_pow, ← map_pow, hG, map_mul, map_mul, hU, zero_mul]
      rw [eq_zero_of_pow_eq_zero this, zero_mul]
    · rw [h_product_bound_2, map_mul] at h
      have h₁ := h.almost_leq_of_scaled hU
      rw [h_ih_result_3 τ ht hc (h_final_bound_2 τ ht (h₁.mono (by omega)) (hQ τ hc s h₁)), mul_zero]

end valuation_weight_filtration
