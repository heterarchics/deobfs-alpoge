module
public import Proofs.weierstrass_sequence_bounds

@[expose] public section

namespace valuation_height_bounds_3

open diophantine_approximation_height_bounds Real WeierstrassCurve

private lemma condition_monotone_in_K_valuation_height_bounds_5 {ε K K' : ℝ} (h : abc_inequality ε K) (hK : K ≤ K') : abc_inequality ε K' := by
  intro a b c ha hb hab habc
  exact (h a b c ha hb hab habc).trans
    (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (Nat.cast_nonneg _) _))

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

private lemma epsilon_bounds_and_identity (m : ℕ) {ε : ℝ} (hε : ε = 1 / (((linear_formula_3m7 m : ℕ) : ℝ) + 1)) :
    0 < ε ∧ ε < 1 / 5 ∧ 6 / (1 - 5 * ε) ≤ 16 ∧
      (1 + ε) * (6 / (1 - 5 * ε)) = 6 + 12 * (1 / ((m : ℝ) + 1)) := by
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  have z_sub_x_ne_zero : ε = 1 / (3 * (m : ℝ) + 8) := by
    rw [hε, linear_formula_3m7]
    push_cast
    ring
  have h1 : 1 - 5 * ε = (3 * (m : ℝ) + 3) / (3 * m + 8) := by
    rw [z_sub_x_ne_zero]
    field_simp
    ring
  refine ⟨by rw [z_sub_x_ne_zero]; positivity, ?_, ?_, ?_⟩
  · rw [z_sub_x_ne_zero, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · rw [h1, div_div_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  · rw [h1, z_sub_x_ne_zero]
    field_simp
    ring

private lemma exponent_bound_transfer {S K' N ε δ : ℝ} (hK : 1 ≤ K') (hN : 0 < N)
    (ha : 6 / (1 - 5 * ε) ≤ 16) (hδ : δ ≤ 1) (he : (1 + ε) * (6 / (1 - 5 * ε)) = 6 + 12 * δ)
    (h : S ≤ 6 ^ 12 * (K' * (36 * N) ^ (1 + ε)) ^ (6 / (1 - 5 * ε))) :
    S ≤ (1296 * K' ^ 2) ^ 12 * N ^ (6 + 12 * δ) := by
  have e : (K' * (36 * N) ^ (1 + ε)) ^ (6 / (1 - 5 * ε)) =
      K' ^ (6 / (1 - 5 * ε)) * 36 ^ (6 + 12 * δ) * N ^ (6 + 12 * δ) := by
    rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul (by positivity), he,
      Real.mul_rpow (by norm_num) hN.le]
    ring
  have h1 : K' ^ (6 / (1 - 5 * ε)) ≤ K' ^ (16 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hK (by push_cast; linarith)
  have h2 : (36 : ℝ) ^ (6 + 12 * δ) ≤ 36 ^ (18 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
  have h3 : K' ^ 16 ≤ K' ^ 24 := pow_le_pow_right₀ hK (by norm_num)
  have h_intro_50 := Real.rpow_pos_of_pos hN (6 + 12 * δ)
  have h_pow_le_12 : 0 ≤ K' ^ (6 / (1 - 5 * ε)) := Real.rpow_nonneg (by linarith) _
  calc S ≤ 6 ^ 12 * (K' * (36 * N) ^ (1 + ε)) ^ (6 / (1 - 5 * ε)) := h
    _ = 6 ^ 12 * (K' ^ (6 / (1 - 5 * ε)) * 36 ^ (6 + 12 * δ) * N ^ (6 + 12 * δ)) := by rw [e]
    _ ≤ 6 ^ 12 * (K' ^ 24 * 36 ^ 18 * N ^ (6 + 12 * δ)) := by
        gcongr
        exact h1.trans h3
    _ = (1296 * K' ^ 2) ^ 12 * N ^ (6 + 12 * δ) := by ring

private lemma negative_exponent_rearrangement {S B N δ : ℝ} (hS : 0 < S) (hB : 0 < B) (hN : 0 < N)
    (h : S ≤ B ^ 12 * N ^ (6 + 12 * δ)) :
    N ^ (-(1 / 2 + δ)) ≤ B * S ^ (-(1 / 12 : ℝ)) := by
  have e : (B ^ 12 * N ^ (6 + 12 * δ)) ^ (-(1 / 12 : ℝ)) = B⁻¹ * N ^ (-(1 / 2 + δ)) := by
    have e1 : ((12 : ℕ) : ℝ) * (-(1 / 12 : ℝ)) = -1 := by norm_num
    have e2 : (6 + 12 * δ) * (-(1 / 12 : ℝ)) = -(1 / 2 + δ) := by ring
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul hB.le, ← Real.rpow_mul hN.le, e1, e2, Real.rpow_neg_one]
  have hmono := Real.rpow_le_rpow_of_nonpos hS h (by norm_num : -(1 / 12 : ℝ) ≤ 0)
  rw [e] at hmono
  calc N ^ (-(1 / 2 + δ)) = B * (B⁻¹ * N ^ (-(1 / 2 + δ))) := by field_simp
    _ ≤ B * S ^ (-(1 / 12 : ℝ)) := mul_le_mul_of_nonneg_left hmono hB.le

theorem main_result_75 : epsilon_K_bound_implies_conclusion_prop := by
  intro hR hP hG K hK m W hΔ exists_orthogonal_nilpotent_element
  obtain ⟨hε0, h_frac_lt_five, ha, he⟩ := epsilon_bounds_and_identity m rfl
  have hK1 : (1 : ℝ) ≤ ((max (K (linear_formula_3m7 m)) 1 : ℕ) : ℝ) := by
    exact_mod_cast le_max_right _ _
  have h_abc_inequality : abc_inequality (1 / (((linear_formula_3m7 m : ℕ) : ℝ) + 1)) ((max (K (linear_formula_3m7 m)) 1 : ℕ) : ℝ) :=
    condition_monotone_in_K_valuation_height_bounds_5 (hK (linear_formula_3m7 m)) (by exact_mod_cast le_max_left _ _)
  have h_dim_bound_6 := hG _ _ hε0 h_frac_lt_five hK1 h_abc_inequality W hΔ exists_orthogonal_nilpotent_element
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  have hδ1 : 1 / ((m : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hN := weierstrass_discriminant_positive W
  have h_u_pos : (0 : ℝ) < ((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) :=
    Int.cast_pos.mpr (weierstrass_c4_c6_max_positive W hΔ)
  have h_s_le_bound := le_trans (Int.cast_le.mpr (le_max_left _ _)) h_dim_bound_6
  have hB := exponent_bound_transfer hK1 hN ha hδ1 he h_s_le_bound
  have key := negative_exponent_rearrangement h_u_pos (by positivity) hN hB
  have hC : ((quadratic_bound_K K m : ℕ) : ℝ) =
      3 * (1296 * ((max (K (linear_formula_3m7 m)) 1 : ℕ) : ℝ) ^ 2) := by
    simp only [quadratic_bound_K, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  have b_pos_2 : (0 : ℝ) ≤ 1296 * ((max (K (linear_formula_3m7 m)) 1 : ℕ) : ℝ) ^ 2 := by positivity
  rw [hC]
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
    have := norm_nonneg ω
    nlinarith

end valuation_height_bounds_3
