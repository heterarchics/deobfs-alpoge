module
public import Proofs.weierstrass_sequence_bounds

@[expose] public section

namespace valuation_height_bounds_3

open diophantine_approximation_height_bounds Real

private lemma condition_monotone_in_K_valuation_height_bounds_5 {ε K K' : ℝ} (h : abc_inequality ε K) (hK : K ≤ K') : abc_inequality ε K' := by
  intro a b c ha hb hab habc
  exact (h a b c ha hb hab habc).trans
    (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (Nat.cast_nonneg _) _))

private lemma one_minus_five_delta_over_36_identity {δ : ℝ} (hδ : 0 < δ) :
    1 - 5 * (δ / (36 + 5 * δ)) = 36 / (36 + 5 * δ) := by
  have hd : (36 + 5 * δ) ≠ 0 := by positivity
  field_simp
  ring

private lemma arithmetic_identity {δ : ℝ} (hδ : 0 < δ) :
    (1 + δ / (36 + 5 * δ)) * ((1 - 5 * (δ / (36 + 5 * δ))) / 6)⁻¹ = 6 + δ := by
  have hd : (36 + 5 * δ) ≠ 0 := by positivity
  have h2 : 1 + δ / (36 + 5 * δ) = (36 + 6 * δ) / (36 + 5 * δ) := by
    field_simp
    ring
  rw [one_minus_five_delta_over_36_identity hδ, h2]
  field_simp
  ring

private lemma inverse_ratio_upper_bound {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ((1 - 5 * (δ / (36 + 5 * δ))) / 6)⁻¹ ≤ 7 := by
  have hd : (36 + 5 * δ) ≠ 0 := by positivity
  have h2 : (36 / (36 + 5 * δ) / 6)⁻¹ = (36 + 5 * δ) / 6 := by
    field_simp
    norm_num
  rw [one_minus_five_delta_over_36_identity hδ, h2]
  linarith

private lemma power_inequality_bound_valuation_height_bounds_5 {M K N a b : ℝ} (hM : 0 < M) (hN : 0 ≤ N) (ha : 0 < a)
    (h : M ^ a ≤ K * N ^ b) : M ≤ K ^ a⁻¹ * N ^ (b * a⁻¹) := by
  have h_sc_reaches : 0 ≤ N ^ b := rpow_nonneg hN b
  have analytic_at_m : 0 < M ^ a := rpow_pos_of_pos hM a
  have hK : 0 ≤ K := by
    by_contra hK
    nlinarith [not_le.mp hK]
  calc M = (M ^ a) ^ a⁻¹ := (rpow_rpow_inv hM.le ha.ne').symm
    _ ≤ (K * N ^ b) ^ a⁻¹ := rpow_le_rpow analytic_at_m.le h (inv_nonneg.mpr ha.le)
    _ = K ^ a⁻¹ * N ^ (b * a⁻¹) := by rw [mul_rpow hK h_sc_reaches, ← rpow_mul hN]

private lemma reciprocal_of_linear_formula_identity (m : ℕ) :
    (1 : ℝ) / ((linear_formula_36m40 m : ℝ) + 1) =
      1 / ((m : ℝ) + 1) / (36 + 5 * (1 / ((m : ℝ) + 1))) := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  simp only [linear_formula_36m40]
  push_cast
  field_simp
  ring

theorem two_hypotheses_imply_conclusion_b_instance : two_hypotheses_imply_conclusion_b := by
  intro hInt h_extra_37 K hK m x y hxy h_main_bound_3
  have hε := reciprocal_of_linear_formula_identity m
  set δ : ℝ := 1 / ((m : ℝ) + 1) with h_det_eq_10
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [h_det_eq_10, div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  set K' : ℝ := ((max (K (linear_formula_36m40 m)) 1 : ℕ) : ℝ) with h_k_def_3
  have h_one_le_k_2 : 1 ≤ K' := by
    rw [h_k_def_3]
    exact_mod_cast le_max_right _ _
  have logHeight_nat_bound : abc_inequality (δ / (36 + 5 * δ)) K' := by
    rw [← hε]
    exact condition_monotone_in_K_valuation_height_bounds_5 (hK _) (by rw [h_k_def_3]; exact_mod_cast le_max_left _ _)
  have hε0 : 0 < δ / (36 + 5 * δ) := by positivity
  have epsilon_minus_one_mem : δ / (36 + 5 * δ) < 1 / 5 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have h_bound_16 := h_extra_37 _ _ hε0 epsilon_minus_one_mem h_one_le_k_2 (hInt _ _ logHeight_nat_bound) x y hxy h_main_bound_3
  have hM : (0 : ℝ) < ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) :=
    Int.cast_pos.mpr ((abs_pos.mpr (sub_ne_zero.mpr hxy)).trans_le (le_max_right _ _))
  have ha : 0 < (1 - 5 * (δ / (36 + 5 * δ))) / 6 := by linarith
  have h := power_inequality_bound_valuation_height_bounds_5 hM (Nat.cast_nonneg _) ha h_bound_16
  rw [arithmetic_identity hδ] at h
  refine h.trans ?_
  have house_pow_le_pow_house : K' ^ ((1 - 5 * (δ / (36 + 5 * δ))) / 6)⁻¹ ≤ K' ^ ((7 : ℕ) : ℝ) :=
    rpow_le_rpow_of_exponent_le h_one_le_k_2 (by exact_mod_cast inverse_ratio_upper_bound hδ hδ1)
  rw [rpow_natCast] at house_pow_le_pow_house
  rw [septic_bound_K, Nat.cast_pow]
  exact mul_le_mul_of_nonneg_right house_pow_le_pow_house (rpow_nonneg (Nat.cast_nonneg _) _)

end valuation_height_bounds_3
