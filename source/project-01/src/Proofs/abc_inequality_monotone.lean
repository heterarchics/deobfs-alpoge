module
public import Proofs.weierstrass_sequence_bounds

@[expose] public section

namespace valuation_height_bounds_3

open diophantine_approximation_height_bounds

private lemma condition_monotone_upper {ε K K' : ℝ} (h : abc_inequality ε K) (hK : K ≤ K') : abc_inequality ε K' := by
  intro a b c ha hb hab habc
  exact (h a b c ha hb hab habc).trans
    (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (Nat.cast_nonneg _) _))

private lemma rational_identity_six_over (m : ℝ) (hm : 0 ≤ m) :
    6 / (1 - 5 * (1 / (36 * m + 41))) = (36 * m + 41) / (6 * (m + 1)) := by
  have h1 : (36 * m + 41) ≠ 0 := by positivity
  have h2 : (m + 1) ≠ 0 := by positivity
  have h3 : 1 - 5 * (1 / (36 * m + 41)) = 36 * (m + 1) / (36 * m + 41) := by
    field_simp
    ring
  rw [h3]
  field_simp
  ring

private lemma rational_identity_product_six (m : ℝ) (hm : 0 ≤ m) :
    (1 + 1 / (36 * m + 41)) * (6 / (1 - 5 * (1 / (36 * m + 41)))) = 6 + 1 / (m + 1) := by
  rw [rational_identity_six_over m hm]
  have h1 : (36 * m + 41) ≠ 0 := by positivity
  have h2 : (m + 1) ≠ 0 := by positivity
  field_simp
  ring

theorem trivial_theorem_1 : four_hypotheses_imply_conclusion := by
  intro hInt orthogonal_nilpotent_hyp h_left_kernel_3 symplectic_faithful K hK m W hΔ exists_orthogonal_nilpotent_element
  set n : ℕ := linear_formula_36m40 m with hn
  set K' : ℝ := ((max (K n) 1 : ℕ) : ℝ) with hK'
  set ε : ℝ := 1 / (36 * (m : ℝ) + 41) with hε
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have h_inv_eq_eps : 1 / ((n : ℝ) + 1) = ε := by
    rw [hn, hε]
    push_cast [linear_formula_36m40]
    ring_nf
  have hK1 : (1 : ℝ) ≤ K' := by
    rw [hK']
    exact_mod_cast le_max_right _ _
  have k_subset_k' : ((K n : ℕ) : ℝ) ≤ K' := by
    rw [hK']
    exact_mod_cast le_max_left _ _
  have h_abc_inequality : abc_inequality ε K' := condition_monotone_upper (h_inv_eq_eps ▸ hK n) k_subset_k'
  have hε0 : 0 < ε := by positivity
  have h_frac_lt_five : ε < 1 / 5 := by
    rw [hε, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hW := symplectic_faithful ε K' hε0 h_frac_lt_five hK1 h_left_kernel_3 (orthogonal_nilpotent_hyp ε K' hε0 h_frac_lt_five hK1 (hInt ε K' h_abc_inequality)) W hΔ exists_orthogonal_nilpotent_element
  set a : ℝ := 6 / (1 - 5 * ε) with ha
  set δ : ℝ := 1 / ((m : ℝ) + 1) with hδ
  have exp_nilpotent_intertiner : (1 + ε) * a = 6 + δ := rational_identity_product_six m hm
  have a_le_seven : a ≤ 7 := by
    rw [ha, hε, rational_identity_six_over m hm, div_le_iff₀ (by positivity)]
    linarith
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by positivity)]
    linarith
  have hN : (0 : ℝ) ≤ curve_radical_bound W := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ K' := zero_le_one.trans hK1
  have h_pow_le_12 : K' ^ a ≤ K' ^ (7 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hK1 (by norm_num; exact a_le_seven)
  have h_radical_pos : (36 : ℝ) ^ (6 + δ) ≤ 36 ^ (7 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num; linarith)
  have hconst : ((explicit_septic_bound_K K m : ℕ) : ℝ) = 6 ^ 12 * 36 ^ 7 * K' ^ 7 := by
    simp only [explicit_septic_bound_K, hK', hn, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [hconst]
  calc ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| : ℤ) : ℝ)
      ≤ ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) := by
        exact_mod_cast max_le_max le_rfl (le_mul_of_one_le_left (abs_nonneg _) (by norm_num))
    _ ≤ 6 ^ 12 * (K' * (36 * (curve_radical_bound W : ℝ)) ^ (1 + ε)) ^ a := hW
    _ = 6 ^ 12 * K' ^ a * 36 ^ (6 + δ) * (curve_radical_bound W : ℝ) ^ (6 + δ) := by
        rw [Real.mul_rpow hK0 (Real.rpow_nonneg (by positivity) _), ← Real.rpow_mul (by positivity),
          exp_nilpotent_intertiner, Real.mul_rpow (by norm_num) hN]
        ring
    _ ≤ 6 ^ 12 * 36 ^ 7 * K' ^ 7 * (curve_radical_bound W : ℝ) ^ (6 + δ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hN _)
        have h1 : 0 ≤ K' ^ a := Real.rpow_nonneg hK0 _
        have h2 : (0 : ℝ) ≤ 36 ^ (6 + δ) := Real.rpow_nonneg (by norm_num) _
        calc 6 ^ 12 * K' ^ a * 36 ^ (6 + δ) = 6 ^ 12 * (K' ^ a * 36 ^ (6 + δ)) := by ring
          _ ≤ 6 ^ 12 * (K' ^ 7 * 36 ^ 7) := by
            gcongr
          _ = 6 ^ 12 * 36 ^ 7 * K' ^ 7 := by ring

end valuation_height_bounds_3
