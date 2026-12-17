module
public import Proofs.faltings_height_weierstrass

public section

namespace valuation_height_bounds_3

open Real WeierstrassCurve

private lemma weierstrass_c4_c6_max_positive (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    0 < max (|W.c₄| ^ 3) (W.c₆ ^ 2) := by
  by_contra h
  rw [not_lt] at h
  have h4 : W.c₄ = 0 := by
    have h3 : |W.c₄| ^ 3 ≤ 0 := (le_max_left _ _).trans h
    have : |W.c₄| ≤ 0 := by
      by_contra h'
      rw [not_le] at h'
      linarith [pow_pos h' 3]
    exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
  have reduction_coordinate_height_dichotomy : W.c₆ = 0 := by
    have : W.c₆ ^ 2 ≤ 0 := (le_max_right _ _).trans h
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm this (sq_nonneg _))
  apply hΔ
  have := W.c_relation
  rw [h4, reduction_coordinate_height_dichotomy] at this
  linarith

private lemma weierstrass_discriminant_positive (W : WeierstrassCurve ℤ) : 0 < (curve_radical_bound W : ℝ) := by
  unfold curve_radical_bound discriminant_radical_bound_valuation_height_bounds_5
  exact_mod_cast Finset.prod_pos fun p hp => by
    have := (Nat.prime_of_mem_primeFactors hp).pos
    split_ifs <;> positivity

private lemma height_map_cast_eq_real_max (W : WeierstrassCurve ℤ) :
    curve_invariant_max_norm (W.map (Int.castRingHom ℂ)) = ((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) := by
  simp only [curve_invariant_max_norm, map_c₄, map_c₆, eq_intCast, Complex.norm_intCast]
  push_cast
  rw [sq_abs]

private lemma real_map_max_eq_int_max (W : WeierstrassCurve ℤ) :
    max (|(W.map (Int.castRingHom ℝ)).c₄| ^ 3) ((W.map (Int.castRingHom ℝ)).c₆ ^ 2) =
      ((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) := by
  simp only [map_c₄, map_c₆, eq_intCast]
  push_cast
  rfl

private lemma height_bound_by_conductor_valuation_height_bounds_5_2 (hG : curve_height_bound_by_radical) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → minimal_discriminant W →
      ((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) ≤ C * (curve_radical_bound W : ℝ) ^ (6 + δ) ∧
      (|W.Δ| : ℝ) ≤ C * (curve_radical_bound W : ℝ) ^ (6 + δ) := by
  obtain ⟨C, hC⟩ := hG δ hδ
  refine ⟨max C 1, by positivity, fun W hΔ hW => ?_⟩
  have h := hC W hΔ hW
  have hN := (Real.rpow_pos_of_pos (weierstrass_discriminant_positive W) (6 + δ)).le
  have hle : C * (curve_radical_bound W : ℝ) ^ (6 + δ) ≤ max C 1 * (curve_radical_bound W : ℝ) ^ (6 + δ) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hN
  push_cast at h ⊢
  exact ⟨(le_max_left _ _).trans (h.trans hle),
    ((le_max_right _ _).trans h).trans hle⟩

private lemma power_inequality_from_height_bound {S C N δ : ℝ} (hS : 0 < S) (hC : 0 < C) (hN : 0 < N)
    (h : S ≤ C * N ^ (6 + 12 * δ)) :
    C ^ (-(1 / 12 : ℝ)) * N ^ (-(1 / 2 + δ)) ≤ S ^ (-(1 / 12 : ℝ)) := by
  have e : C ^ (-(1 / 12 : ℝ)) * N ^ (-(1 / 2 + δ)) =
      (C * N ^ (6 + 12 * δ)) ^ (-(1 / 12 : ℝ)) := by
    rw [Real.mul_rpow hC.le (Real.rpow_nonneg hN.le _), ← Real.rpow_mul hN.le]
    congr 2
    ring
  rw [e]
  exact Real.rpow_le_rpow_of_nonpos hS h (by norm_num)

private lemma power_inequality_and_height_bound_imply_szpiro (hA : archimedean_height_power_inequality) (hG : curve_height_bound_by_radical) : szpiro_conjecture_valuation_height_bounds_5 := by
  intro δ hδ
  obtain ⟨C, hC, hS⟩ := height_bound_by_conductor_valuation_height_bounds_5_2 hG (by positivity : 0 < 12 * δ)
  refine ⟨log C / 12, fun W hΔ hW => ?_⟩
  have h_u_pos : (0 : ℝ) < ((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) :=
    Int.cast_pos.mpr (weierstrass_c4_c6_max_positive W hΔ)
  have disc_ne_zero_2 : (W.map (Int.castRingHom ℂ)).Δ ≠ 0 := by
    rw [map_Δ, eq_intCast]
    exact_mod_cast hΔ
  have ha_applied := hA _ disc_ne_zero_2
  rw [height_map_cast_eq_real_max] at ha_applied
  have hN := weierstrass_discriminant_positive W
  have ideal_restriction_norm_bound : 0 < ((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) ^ (-(1 / 6 : ℝ)) :=
    Real.rpow_pos_of_pos h_u_pos _
  have nonvanishing_log_representation : log (((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) ^ (-(1 / 6 : ℝ))) ≤
      log (complex_archimedean_height_factor (W.map (Int.castRingHom ℂ))) := Real.log_le_log ideal_restriction_norm_bound ha_applied
  rw [Real.log_rpow h_u_pos] at nonvanishing_log_representation
  have h_log_le_3 := Real.log_le_log h_u_pos (hS W hΔ hW).1
  rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hN _).ne', Real.log_rpow hN] at h_log_le_3
  unfold integral_height_integer_curve
  nlinarith

private lemma three_hypotheses_imply_discriminant_bound (hR : height_lower_bound_c4_c6) (hP : lattice_norm_lower_bound_by_height_valuation_height_bounds_5_2) (hG : curve_height_bound_by_radical) :
    szpiro_discriminant_bound := by
  intro δ hδ
  obtain ⟨C, hC, hS⟩ := height_bound_by_conductor_valuation_height_bounds_5_2 hG (by positivity : 0 < 12 * δ)
  refine ⟨(1 / 3) * C ^ (-(1 / 12 : ℝ)), by positivity, fun W hΔ hW => ?_⟩
  have h_u_pos : (0 : ℝ) < ((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) :=
    Int.cast_pos.mpr (weierstrass_c4_c6_max_positive W hΔ)
  have key := power_inequality_from_height_bound h_u_pos hC (weierstrass_discriminant_positive W) (hS W hΔ hW).1
  have hpos : 0 ≤ C ^ (-(1 / 12 : ℝ)) * (curve_radical_bound W : ℝ) ^ (-(1 / 2 + δ)) := by positivity
  constructor
  · have h_inv_aeval_in_r : (W.map (Int.castRingHom ℝ)).Δ ≠ 0 := by
      rw [map_Δ, eq_intCast]
      exact_mod_cast hΔ
    have h := hR _ h_inv_aeval_in_r
    rw [real_map_max_eq_int_max] at h
    nlinarith
  · intro L hL ω hω h_orthogonal_nilpotent
    have h := hP _ L hL ω hω h_orthogonal_nilpotent
    rw [height_map_cast_eq_real_max] at h
    nlinarith

private lemma divisor_subpolynomial_and_height_bound_imply_divisor_bound (hD : prime_power_epsilon_bounds) (hG : curve_height_bound_by_radical) : divisor_function_bound_valuation_height_bounds_5 := by
  intro δ hδ
  obtain ⟨C, hC, hS⟩ := height_bound_by_conductor_valuation_height_bounds_5_2 hG (by norm_num : (0 : ℝ) < 1)
  obtain ⟨D, hD'⟩ := hD (δ / 7) (by positivity)
  refine ⟨max D 0 * C ^ (δ / 7), fun W hΔ hW => ?_⟩
  have hn : W.Δ.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hΔ
  rw [← Nat.card_divisors hn]
  have hN := weierstrass_discriminant_positive W
  have h1 := hD' W.Δ.natAbs
  have hcast : ((W.Δ.natAbs : ℕ) : ℝ) = |(W.Δ : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have h7 : |(W.Δ : ℝ)| ≤ C * (curve_radical_bound W : ℝ) ^ (7 : ℕ) := by
    have := (hS W hΔ hW).2
    norm_num at this
    exact this
  have house_pow_le_pow_house : ((W.Δ.natAbs : ℕ) : ℝ) ^ (δ / 7) ≤ C ^ (δ / 7) * (curve_radical_bound W : ℝ) ^ δ := by
    rw [hcast]
    calc |(W.Δ : ℝ)| ^ (δ / 7) ≤ (C * (curve_radical_bound W : ℝ) ^ (7 : ℕ)) ^ (δ / 7) :=
          Real.rpow_le_rpow (abs_nonneg _) h7 (by positivity)
      _ = C ^ (δ / 7) * (curve_radical_bound W : ℝ) ^ δ := by
          rw [Real.mul_rpow hC.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hN.le]
          congr 2
          push_cast
          ring
  have hnn : 0 ≤ ((W.Δ.natAbs : ℕ) : ℝ) ^ (δ / 7) := by positivity
  calc ((W.Δ.natAbs.divisors.card : ℕ) : ℝ) ≤ D * ((W.Δ.natAbs : ℕ) : ℝ) ^ (δ / 7) := h1
    _ ≤ max D 0 * ((W.Δ.natAbs : ℕ) : ℝ) ^ (δ / 7) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hnn
    _ ≤ max D 0 * (C ^ (δ / 7) * (curve_radical_bound W : ℝ) ^ δ) :=
        mul_le_mul_of_nonneg_left house_pow_le_pow_house (le_max_right _ _)
    _ = max D 0 * C ^ (δ / 7) * (curve_radical_bound W : ℝ) ^ δ := by ring

theorem main_unconditional_multi_conclusion : conjecture_multi_conclusion := fun hA hR hP hD hG =>
  ⟨power_inequality_and_height_bound_imply_szpiro hA hG, three_hypotheses_imply_discriminant_bound hR hP hG, divisor_subpolynomial_and_height_bound_imply_divisor_bound hD hG⟩

end valuation_height_bounds_3
