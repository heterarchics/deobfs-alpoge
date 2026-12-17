module
public import Auxiliary.polynomial_split_height
public import Auxiliary.weighted_degree_filtration
public import Auxiliary.graded_taylor_elimination

@[expose] public section

noncomputable section
namespace valuation_weight_filtration
open MvPolynomial
open scoped Polynomial ENNReal

theorem auxiliary_degree_bound_existence (l M : ℕ) : ∃ D : ℕ, ∀ {σ α k : Type} [Field k] [Infinite k] {w rk : σ → ℕ}
    {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}, good_shift_structure w rk T →
    ∀ (P : MvPolynomial σ k) (N s : ℕ), P ≠ 0 → P ∈ supported k {v | rk v < l} → mv_polynomial_weight_bounded w N P →
      0 < s → N ≤ M * s → ∃ H : MvPolynomial σ k, H ≠ 0 ∧ mv_polynomial_weight_bounded w D H ∧
        ∀ τ, principal_element_conditions rk τ → pairwise_orthogonality T τ → mv_polynomial_weight_lower_bound w s (τ P) → constantCoeff (τ H) = 0 := by
  induction l generalizing M with
  | zero =>
    refine ⟨0, ?_⟩
    intro σ α k _ _ w rk T _ P N s hP hl _ hs _
    refine ⟨1, one_ne_zero, by rw [← C_1]; exact mv_polynomial_weight_bounded.C 0 1, fun τ _ _ independent_on_Z => ?_⟩
    simp only [Nat.not_lt_zero, Set.ofPred_false, supported_empty] at hl
    obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 hl
    rw [AlgHom.commutes, algebraMap_eq] at independent_on_Z
    have := independent_on_Z 0 (by simpa using hP)
    simp at this
    omega
  | succ l ih =>
    obtain ⟨D₁, obtain_extra_2⟩ := ih (8 * (2 * M + 1) ^ 2)
    refine ⟨2 * M + D₁, ?_⟩
    intro σ α k _ _ w rk T hT P N s hP hl hN hs hM
    obtain ⟨H₀, U, P₁, r, h_mem_ideal, h_split_property, rfl, hU, hsq⟩ := split w hP hN hs hM
    have hP₁ : P₁ ≠ 0 := right_ne_zero_of_mul hP
    have hN₁ : mv_polynomial_weight_bounded w N P₁ := hN.congruent_mod_divisor hP (dvd_mul_left P₁ U)
    have hl₁ := supported_of_dvd hl hP (dvd_mul_left P₁ U)
    obtain ⟨Q, hPQ, h_sign_map, hQl, hQ⟩ := one_point_to_sign_map (t := (s - 1) / 2) hT hP₁ hN₁ hl₁
      fun F a hF ha => by have := hsq F a hF ha; omega
    have hM' : N ≤ 2 * M * (s - (s - 1) / 2) :=
      hM.trans (by rw [mul_assoc, mul_left_comm]; exact Nat.mul_le_mul_left M (by omega))
    obtain ⟨R, N', s', hR, radius_bound_2, h_s_eq_2, hs', hN', h_r_exists_2⟩ :=
      elim hT.weight_positive hT.enumeration_index_injective hP₁ hPQ hl₁ hQl hN₁ h_sign_map (by omega) hM'
    obtain ⟨H₁, hH₁, h_bound_116, h_remainder_6⟩ := obtain_extra_2 hT R N' s' hR radius_bound_2 h_s_eq_2 hs' hN'
    refine ⟨H₀ * H₁, mul_ne_zero h_mem_ideal hH₁, h_split_property.mul h_bound_116, fun τ hτ hc independent_on_Z => ?_⟩
    rw [map_mul, map_mul]
    by_cases h0 : constantCoeff (τ H₀) = 0
    · rw [h0, zero_mul]
    have hd := map_dvd constantCoeff (map_dvd τ hU)
    rw [map_pow, map_pow] at hd
    have h_scaled_leq := mv_polynomial_weight_lower_bound.approx_le_of_scaled (by rwa [map_mul] at independent_on_Z) fun h => h0 <|
      eq_zero_of_pow_eq_zero (by rwa [h, zero_dvd_iff] at hd)
    rw [h_remainder_6 τ hτ hc (h_r_exists_2 τ hτ (h_scaled_leq.mono (Nat.sub_le _ _)) (hQ τ hc s h_scaled_leq)), mul_zero]
end valuation_weight_filtration
