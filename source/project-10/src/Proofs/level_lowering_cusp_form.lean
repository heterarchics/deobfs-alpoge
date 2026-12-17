module
public import Proofs.newform_cusp_height_bounds

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private theorem power_bound_via_divisor {M N : ℕ} {s S : ℝ} (hM : 1 ≤ M) (hNM : N ∣ M)
    (hMN : M ∣ 2 ^ 12 * 3 ^ 3 * N) (hs : 0 ≤ s) (hsS : s ≤ S) :
    (M : ℝ) ^ s ≤ ((2 : ℝ) ^ 12 * 3 ^ 3) ^ S * (N : ℝ) ^ s := by
  have hN : 0 < N := Nat.pos_of_ne_zero fun h => by
    rw [h, zero_dvd_iff] at hNM
    omega
  have hle : M ≤ 2 ^ 12 * 3 ^ 3 * N := Nat.le_of_dvd (by positivity) hMN
  have h_cast_le : (M : ℝ) ≤ (2 : ℝ) ^ 12 * 3 ^ 3 * N := by exact_mod_cast hle
  calc (M : ℝ) ^ s ≤ ((2 : ℝ) ^ 12 * 3 ^ 3 * N) ^ s := rpow_le_rpow (Nat.cast_nonneg _) h_cast_le hs
    _ = ((2 : ℝ) ^ 12 * 3 ^ 3) ^ s * (N : ℝ) ^ s := mul_rpow (by positivity) (Nat.cast_nonneg _)
    _ ≤ ((2 : ℝ) ^ 12 * 3 ^ 3) ^ S * (N : ℝ) ^ s :=
      mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le (by norm_num) hsS)
        (rpow_nonneg (Nat.cast_nonneg _) _)

private theorem level_lowering_existence (hU : existence_of_period_pair_valuation_height_bounds_5_2) (hE : lfunction_is_hasse)
    (hF : nonzero_leading_coeff_implies_newform_valuation_height_bounds_5_2) (hC : conductor_divides_level_valuation_height_bounds_5_3) (hL : conductor_divides_discriminant_bound_valuation_height_bounds_5_2) (hMod : exists_cusp_form_matching_Lfunction)
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (hW : minimal_discriminant W) :
    ∃ (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2), elliptic_cusp_form_setup W L f ∧
      is_period_function f ∧ curve_radical_bound W ∣ M ∧ M ∣ 2 ^ 12 * 3 ^ 3 * curve_radical_bound W := by
  have h_poly_def : (W.baseChange ℚ).Δ ≠ 0 := by
    simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] using hΔ
  have disc_ne_zero_2 : (W.map (Int.castRingHom ℂ)).Δ ≠ 0 := by
    simpa [WeierstrassCurve.map_Δ] using hΔ
  obtain ⟨M, f, hM, hf, hfr⟩ := hMod _ h_poly_def
  obtain ⟨L, h_intro_var_26⟩ := hU _ disc_ne_zero_2
  have ha := hE W hΔ hW
  have h_cover_3 := hF M f _ hM hf (by rw [ha.2.1]; exact one_ne_zero) hfr
  exact ⟨L, M, f, ⟨hΔ, hW, h_intro_var_26, hM, hf⟩, hfr, hC W M f _ hΔ ha hf, hL W _ M hΔ ha h_cover_3⟩

theorem prop_chain_b_main_result : long_implication_chain_to_height_bounds := by
  intro hU hE hF hC hL _ _ algebraic_input h_mod_condition hMod
  refine ⟨fun δ hδ => ?_, fun r k δ hδ => ?_⟩
  · obtain ⟨C, hC'⟩ := algebraic_input δ hδ
    refine ⟨C * ((2 : ℝ) ^ 12 * 3 ^ 3) ^ (2 + δ), fun W hΔ hW => ?_⟩
    obtain ⟨L, M, f, hD, -, hNM, hMN⟩ := level_lowering_existence hU hE hF hC hL hMod W hΔ hW
    obtain ⟨c, D, hc, hP, total_coeff_degree, h_obtain_mid⟩ := hC' W L M f hD
    refine ⟨L, M, f, c, D, hD, hNM, hMN, hc, hP, total_coeff_degree, ?_⟩
    have house_pow_le_pow_house := power_bound_via_divisor (s := 2 + δ) hD.2.2.2.1 hNM hMN (by positivity) le_rfl
    have m_pos_x : 0 < (M : ℝ) ^ (2 + δ) := rpow_pos_of_pos (Nat.cast_pos.mpr hD.2.2.2.1) _
    have valuation_compat_2 : 0 ≤ C := by
      by_contra h
      have hneg : C * (M : ℝ) ^ (2 + δ) < 0 := mul_neg_of_neg_of_pos (not_le.mp h) m_pos_x
      linarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
    calc (D : ℝ) ≤ C * (M : ℝ) ^ (2 + δ) := h_obtain_mid
      _ ≤ C * (((2 : ℝ) ^ 12 * 3 ^ 3) ^ (2 + δ) * (curve_radical_bound W : ℝ) ^ (2 + δ)) :=
        mul_le_mul_of_nonneg_left house_pow_le_pow_house valuation_compat_2
      _ = C * ((2 : ℝ) ^ 12 * 3 ^ 3) ^ (2 + δ) * (curve_radical_bound W : ℝ) ^ (2 + δ) := by ring
  · obtain ⟨C, hC'⟩ := h_mod_condition r k δ hδ
    refine ⟨C * ((2 : ℝ) ^ 12 * 3 ^ 3) ^ (3 / 4 + δ), fun W G θ hΔ hW hG hθ P hP => ?_⟩
    obtain ⟨L, M, f, hD, hfr, hNM, hMN⟩ := level_lowering_existence hU hE hF hC hL hMod W hΔ hW
    have hadm : valid_params_structure f G θ := hθ.elim (fun h => Or.inr ⟨h, hfr⟩) Or.inl
    have hB := hC' W L M f G θ hD hG hadm P hP
    have h_siegel_exists : 0 ≤ θ := by
      rcases hθ with h | h
      · rw [h]; norm_num
      · rw [h.1]
    have h_theta_le_bound : θ ≤ 1 / 4 := by
      rcases hθ with h | h
      · rw [h]
      · rw [h.1]; norm_num
    have house_pow_le_pow_house := power_bound_via_divisor (s := 1 / 2 + θ + δ) (S := 3 / 4 + δ) hD.2.2.2.1 hNM hMN
      (by linarith) (by linarith)
    have m_pos_x : 0 < (M : ℝ) ^ (1 / 2 + θ + δ) :=
      rpow_pos_of_pos (Nat.cast_pos.mpr hD.2.2.2.1) _
    by_cases hCX : 0 ≤ C * (real_archimedean_height_factor (W.map (Int.castRingHom ℝ)) * height_pairing_determinant (W.baseChange ℚ) P)
    · calc ‖iteratedDeriv r G 1‖ / r.factorial * (torsion_cardinality (W.baseChange ℚ) : ℝ) ^ 2
          ≤ C * (M : ℝ) ^ (1 / 2 + θ + δ) * real_archimedean_height_factor (W.map (Int.castRingHom ℝ)) *
              height_pairing_determinant (W.baseChange ℚ) P := hB
        _ = C * (real_archimedean_height_factor (W.map (Int.castRingHom ℝ)) * height_pairing_determinant (W.baseChange ℚ) P) *
              (M : ℝ) ^ (1 / 2 + θ + δ) := by ring
        _ ≤ C * (real_archimedean_height_factor (W.map (Int.castRingHom ℝ)) * height_pairing_determinant (W.baseChange ℚ) P) *
              (((2 : ℝ) ^ 12 * 3 ^ 3) ^ (3 / 4 + δ) * (curve_radical_bound W : ℝ) ^ (1 / 2 + θ + δ)) :=
          mul_le_mul_of_nonneg_left house_pow_le_pow_house hCX
        _ = C * ((2 : ℝ) ^ 12 * 3 ^ 3) ^ (3 / 4 + δ) * (curve_radical_bound W : ℝ) ^ (1 / 2 + θ + δ) *
              real_archimedean_height_factor (W.map (Int.castRingHom ℝ)) * height_pairing_determinant (W.baseChange ℚ) P := by ring
    · exfalso
      have hQ : 0 ≤ ‖iteratedDeriv r G 1‖ / r.factorial *
          (torsion_cardinality (W.baseChange ℚ) : ℝ) ^ 2 := by positivity
      have hneg : C * (real_archimedean_height_factor (W.map (Int.castRingHom ℝ)) * height_pairing_determinant (W.baseChange ℚ) P) *
          (M : ℝ) ^ (1 / 2 + θ + δ) < 0 := mul_neg_of_neg_of_pos (not_le.mp hCX) m_pos_x
      have heq : C * (M : ℝ) ^ (1 / 2 + θ + δ) * real_archimedean_height_factor (W.map (Int.castRingHom ℝ)) *
          height_pairing_determinant (W.baseChange ℚ) P = C * (real_archimedean_height_factor (W.map (Int.castRingHom ℝ)) *
            height_pairing_determinant (W.baseChange ℚ) P) * (M : ℝ) ^ (1 / 2 + θ + δ) := by ring
      linarith

end valuation_height_bounds_4
