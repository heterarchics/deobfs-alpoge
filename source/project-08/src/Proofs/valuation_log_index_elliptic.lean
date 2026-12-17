module
public import Proofs.local_height_estimates

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open valuation_height_bounds_4 IsDedekindDomain NumberField

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private lemma valuation_mul_modular_forms_eisenstein_galois {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    local_deficiency w (x * y) = local_deficiency w x + local_deficiency w y := by
  unfold local_deficiency
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private lemma valuation_div_modular_forms_eisenstein_galois_3 {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    local_deficiency w (x / y) = local_deficiency w x - local_deficiency w y := by
  unfold local_deficiency
  rw [map_div₀, WithZero.log_div ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private lemma exponent_pow_nat_mul (x : L) (n : ℕ) : local_deficiency w (x ^ n) = n * local_deficiency w x := by
  unfold local_deficiency
  rw [map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

private lemma valuation_zero_modular_forms_eisenstein_galois : local_deficiency w (0 : L) = 0 := by
  unfold local_deficiency
  rw [map_zero, WithZero.log_zero, neg_zero]

private lemma valuation_unit_2 {x : L} (hx : w.valuation L x = 1) : local_deficiency w x = 0 := by
  unfold local_deficiency
  rw [hx, WithZero.log_one, neg_zero]

private lemma valuation_pos_iff_lt_one_valuation_and_height_theory {x : L} (hx : x ≠ 0) : 0 < local_deficiency w x ↔ w.valuation L x < 1 := by
  unfold local_deficiency
  rw [neg_pos, ← WithZero.log_one, WithZero.log_lt_log ((Valuation.ne_zero_iff _).2 hx) one_ne_zero]

private lemma valuation_1728_from_6 (reduction_coordinate_height_dichotomy : w.valuation L 6 = 1) : w.valuation L 1728 = 1 := by
  have h2 : w.valuation L 2 ≤ 1 := by
    have h := w.valuation_le_one (K := L) (2 : 𝓞 L)
    exact_mod_cast h
  have h3 : w.valuation L 3 ≤ 1 := by
    have h := w.valuation_le_one (K := L) (3 : 𝓞 L)
    exact_mod_cast h
  have h23 : w.valuation L 2 * w.valuation L 3 = 1 := by
    rw [← map_mul, show (2 : L) * 3 = 6 by norm_num, reduction_coordinate_height_dichotomy]
  have h2' : w.valuation L 2 = 1 := by
    refine le_antisymm h2 ?_
    calc 1 = w.valuation L 2 * w.valuation L 3 := h23.symm
      _ ≤ w.valuation L 2 * 1 := by gcongr
      _ = w.valuation L 2 := mul_one _
  have h_g3_fixed : w.valuation L 3 = 1 := by rwa [h2', one_mul] at h23
  rw [show (1728 : L) = 2 ^ 6 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, h2', h_g3_fixed, one_pow, one_pow,
    one_mul]

private lemma valuation_relation_c4_c6_discriminant {c₄ c₆ Δ : L} (hdisc : 1728 * Δ = c₄ ^ 3 - c₆ ^ 2) (hΔ : Δ ≠ 0)
    (hunit : w.valuation L 1728 = 1) (hpos : 0 < local_deficiency w (c₄ ^ 3 / Δ)) :
    3 * local_deficiency w c₄ - local_deficiency w Δ = local_deficiency w (c₄ ^ 3 / Δ) ∧ 2 * local_deficiency w c₆ - local_deficiency w Δ = 0 := by
  have hsub : c₄ ^ 3 / Δ - 1728 = c₆ ^ 2 / Δ := by
    field_simp
    linear_combination -hdisc
  have hc₄ : c₄ ≠ 0 := by
    rintro rfl
    rw [zero_pow three_ne_zero, zero_div, valuation_zero_modular_forms_eisenstein_galois] at hpos
    exact lt_irrefl _ hpos
  have hj : c₄ ^ 3 / Δ ≠ 0 := div_ne_zero (pow_ne_zero _ hc₄) hΔ
  have hlt : w.valuation L (c₄ ^ 3 / Δ) < w.valuation L 1728 := hunit ▸ (valuation_pos_iff_lt_one_valuation_and_height_theory w hj).1 hpos
  have complex_sign_to_zmod2 : w.valuation L (c₄ ^ 3 / Δ - 1728) = 1 := by
    rw [Valuation.map_sub_eq_of_lt_right _ hlt, hunit]
  have c6_ne_zero : c₆ ≠ 0 := by
    rintro rfl
    rw [hsub, zero_pow two_ne_zero, zero_div, map_zero] at complex_sign_to_zmod2
    exact zero_ne_one complex_sign_to_zmod2
  have hb := valuation_unit_2 w complex_sign_to_zmod2
  rw [hsub, valuation_div_modular_forms_eisenstein_galois_3 w (pow_ne_zero _ c6_ne_zero) hΔ, exponent_pow_nat_mul] at hb
  rw [valuation_div_modular_forms_eisenstein_galois_3 w (pow_ne_zero _ hc₄) hΔ, exponent_pow_nat_mul]
  push_cast at hb ⊢
  constructor <;> linarith

theorem schwarz_lemma_with_derivations_modular_forms_eisenstein_galois : local_inequality_c4_c6 := by
  intro L _ _ w c₄ c₆ Δ y k hdisc hΔ hy reduction_coordinate_height_dichotomy hj hk hN
  have hunit := valuation_1728_from_6 w reduction_coordinate_height_dichotomy
  have hN' : local_deficiency w (y ^ 24 / Δ ^ (2 * k)) = 24 * local_deficiency w y - (2 * k : ℕ) * local_deficiency w Δ := by
    rw [valuation_div_modular_forms_eisenstein_galois_3 w (pow_ne_zero _ hy) (pow_ne_zero _ hΔ), exponent_pow_nat_mul, exponent_pow_nat_mul]
    push_cast
    ring
  rw [hN'] at hN ⊢
  have hsub : c₄ ^ 3 / Δ - 1728 = c₆ ^ 2 / Δ := by
    field_simp
    linear_combination -hdisc
  unfold k_mod_a_conductor_value
  split_ifs with hB hA₁ hA₂
  · have c6_ne_zero : c₆ ≠ 0 := by
      rintro rfl
      rw [hsub, zero_pow two_ne_zero, zero_div, valuation_zero_modular_forms_eisenstein_galois] at hB
      exact zero_ne_one hB
    have hc₄ : c₄ ≠ 0 := by
      rintro rfl
      rw [zero_pow three_ne_zero, zero_div, zero_sub] at hB
      unfold local_deficiency at hB
      rw [Valuation.map_neg, hunit, WithZero.log_one, neg_zero] at hB
      exact zero_ne_one hB
    have eval2_eq_upper_half : local_deficiency w (c₄ ^ 3 / Δ) = 0 := by
      by_contra kernel_nonzero
      have h₁ := (valuation_pos_iff_lt_one_valuation_and_height_theory w (div_ne_zero (pow_ne_zero _ hc₄) hΔ)).1
        (lt_of_le_of_ne hj (Ne.symm kernel_nonzero))
      have hs : c₄ ^ 3 / Δ - 1728 ≠ 0 := by
        rw [hsub]
        exact div_ne_zero (pow_ne_zero _ c6_ne_zero) hΔ
      have h₂ := (valuation_pos_iff_lt_one_valuation_and_height_theory w hs).1 (by rw [hB]; exact one_pos)
      have hle := Valuation.map_sub (w.valuation L) (c₄ ^ 3 / Δ) (c₄ ^ 3 / Δ - 1728)
      rw [sub_sub_cancel, hunit] at hle
      exact absurd hle (not_le.2 (max_lt h₁ h₂))
    rw [hsub, valuation_div_modular_forms_eisenstein_galois_3 w (pow_ne_zero _ c6_ne_zero) hΔ, exponent_pow_nat_mul] at hB
    rw [valuation_div_modular_forms_eisenstein_galois_3 w (pow_ne_zero _ hc₄) hΔ, exponent_pow_nat_mul] at eval2_eq_upper_half
    push_cast at hB eval2_eq_upper_half
    rcases hk with rfl | ⟨rfl, -⟩ <;> · push_cast at hN ⊢; omega
  · obtain ⟨rfl, hA⟩ := hA₁
    obtain ⟨ha, hb⟩ := valuation_relation_c4_c6_discriminant w hdisc hΔ hunit (by rw [hA]; exact one_pos)
    rw [hA] at ha
    push_cast at hN ⊢
    omega
  · obtain ⟨rfl, hA⟩ := hA₂
    obtain ⟨ha, hb⟩ := valuation_relation_c4_c6_discriminant w hdisc hΔ hunit (by rw [hA]; exact two_pos)
    rw [hA] at ha
    push_cast at hN ⊢
    omega
  · exact_mod_cast hN

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
