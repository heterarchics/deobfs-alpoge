module
public import Proofs.sieve_weight_bounds

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private theorem power_bound_via_divisor {M N : ℕ} {s S : ℝ} (hM : 1 ≤ M) (hNM : N ∣ M)
    (hMN : M ∣ 2 ^ 12 * 3 ^ 3 * N) (hs : 0 ≤ s) (hsS : s ≤ S) :
    (M : ℝ) ^ s ≤ ((2 : ℝ) ^ 12 * 3 ^ 3) ^ S * (N : ℝ) ^ s := by
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h, zero_dvd_iff] at hNM
      omega
    · exact h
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

private theorem reciprocal_bound (n : ℕ) : 0 ≤ 1 / ((n : ℝ) + 1) ∧ 1 / ((n : ℝ) + 1) ≤ 1 := by
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem zeta_10_irrationality_main : modular_correspondence_conjunctive_bound := by
  intro D S hU hE hF hC hL algebraic_input h_mod_condition hMod
  refine ⟨fun n W hΔ hW => ?_, fun r k n W G θ hΔ hW hG hθ P hP => ?_⟩
  · obtain ⟨-, hδ1⟩ := reciprocal_bound n
    obtain ⟨L, M, f, hD, -, hNM, hMN⟩ := level_lowering_existence hU hE hF hC hL hMod W hΔ hW
    obtain ⟨c, d, hc, hP, total_coeff_degree, h_obtain_mid⟩ := algebraic_input n W L M f hD
    refine ⟨L, M, f, c, d, hD, hNM, hMN, hc, hP, total_coeff_degree, ?_⟩
    have house_pow_le_pow_house := power_bound_via_divisor (s := 2 + 1 / ((n : ℝ) + 1)) (S := 3) hD.2.2.2.1 hNM hMN
      (by positivity) (by linarith)
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast] at house_pow_le_pow_house
    have hD0 : (0 : ℝ) ≤ D n := Nat.cast_nonneg _
    calc (d : ℝ) ≤ D n * (M : ℝ) ^ (2 + 1 / ((n : ℝ) + 1)) := h_obtain_mid
      _ ≤ D n * (((2 : ℝ) ^ 12 * 3 ^ 3) ^ 3 *
            (curve_radical_bound W : ℝ) ^ (2 + 1 / ((n : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left house_pow_le_pow_house hD0
      _ = (scaled_discriminant_bound D n : ℝ) *
            (curve_radical_bound W : ℝ) ^ (2 + 1 / ((n : ℝ) + 1)) := by
        simp only [scaled_discriminant_bound]
        push_cast
        ring
  · obtain ⟨h_delta_nonneg, hδ1⟩ := reciprocal_bound n
    obtain ⟨L, M, f, hD, hfr, hNM, hMN⟩ := level_lowering_existence hU hE hF hC hL hMod W hΔ hW
    have hadm : valid_params_structure f G θ := hθ.elim (fun h => Or.inr ⟨h, hfr⟩) Or.inl
    have hB := h_mod_condition r k n W L M f G θ hD hG hadm P hP
    have h_siegel_exists : 0 ≤ θ := by
      rcases hθ with h | h
      · rw [h]; norm_num
      · rw [h.1]
    have h_theta_le_bound : θ ≤ 1 / 4 := by
      rcases hθ with h | h
      · rw [h]
      · rw [h.1]; norm_num
    set δ : ℝ := 1 / ((n : ℝ) + 1) with hδ
    have house_pow_le_pow_house := power_bound_via_divisor (s := 1 / 2 + θ + δ) (S := 2) hD.2.2.2.1 hNM hMN
      (by linarith) (by linarith)
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast] at house_pow_le_pow_house
    have m_pos_x : 0 < (M : ℝ) ^ (1 / 2 + θ + δ) :=
      rpow_pos_of_pos (Nat.cast_pos.mpr hD.2.2.2.1) _
    have hQ : 0 ≤ ‖iteratedDeriv r G 1‖ / r.factorial *
        (torsion_cardinality (W.baseChange ℚ) : ℝ) ^ 2 := by positivity
    set X : ℝ := real_archimedean_height_factor (W.map (Int.castRingHom ℝ)) * height_pairing_determinant (W.baseChange ℚ) P with hX
    have hconst : (scaled_s_bound S r k n : ℝ) = S r k n * ((2 : ℝ) ^ 12 * 3 ^ 3) ^ 2 := by
      simp only [scaled_s_bound]
      push_cast
      ring
    rw [hconst]
    by_cases hCX : 0 ≤ (S r k n : ℝ) * X
    · calc ‖iteratedDeriv r G 1‖ / r.factorial * (torsion_cardinality (W.baseChange ℚ) : ℝ) ^ 2
          ≤ S r k n * (M : ℝ) ^ (1 / 2 + θ + δ) * real_archimedean_height_factor (W.map (Int.castRingHom ℝ)) *
              height_pairing_determinant (W.baseChange ℚ) P := hB
        _ = S r k n * X * (M : ℝ) ^ (1 / 2 + θ + δ) := by rw [hX]; ring
        _ ≤ S r k n * X * (((2 : ℝ) ^ 12 * 3 ^ 3) ^ 2 * (curve_radical_bound W : ℝ) ^ (1 / 2 + θ + δ)) :=
          mul_le_mul_of_nonneg_left house_pow_le_pow_house hCX
        _ = S r k n * ((2 : ℝ) ^ 12 * 3 ^ 3) ^ 2 * (curve_radical_bound W : ℝ) ^ (1 / 2 + θ + δ) *
              real_archimedean_height_factor (W.map (Int.castRingHom ℝ)) * height_pairing_determinant (W.baseChange ℚ) P := by
          rw [hX]; ring
    · exfalso
      have hneg : (S r k n : ℝ) * X * (M : ℝ) ^ (1 / 2 + θ + δ) < 0 :=
        mul_neg_of_neg_of_pos (not_le.mp hCX) m_pos_x
      have heq : (S r k n : ℝ) * (M : ℝ) ^ (1 / 2 + θ + δ) *
          real_archimedean_height_factor (W.map (Int.castRingHom ℝ)) * height_pairing_determinant (W.baseChange ℚ) P =
            S r k n * X * (M : ℝ) ^ (1 / 2 + θ + δ) := by
        rw [hX]; ring
      linarith

end valuation_height_bounds_4
