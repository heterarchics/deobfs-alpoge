module
public import Proofs.lattice_search_constructions

@[expose] public section

noncomputable section

namespace spectral_character_approximation.lattice_approximation_and_height_bounds.asymptotic_T_beta_inequality

theorem asymptotic_inequality_T_beta {T β a hi lattice_height_bound e H : ℝ} (hT : 100 ≤ T) (hβ : 0 < β) (ha : T ^ 60 * β ≤ a)
    (hhi : hi ≤ β * T ^ 2) (hθ : 0 ≤ lattice_height_bound) (he0 : 0 ≤ e) (he : e ≤ β ^ 2 * T ^ 30) (hH : 3 * H ≤ e) :
    6 * e + (hi * a * (lattice_height_bound + √T * (4 * T ^ (-9 : ℤ))) + 3 * H) ≤ a * (β * T ^ 2) * (lattice_height_bound + T ^ (-8 : ℤ)) := by
  have valuation_subring_integral : 0 < T := by linarith
  have analytic_approx : 1 ≤ T := by linarith
  have ha0 : 0 ≤ a := le_trans (by positivity) ha
  set X : ℝ := T ^ (-9 : ℤ) with h_ratio_quantity_eq
  have h_log_height_nonneg_4 : 0 < X := zpow_pos valuation_subring_integral _
  have h_pow_le_bound_2 : T ^ (-8 : ℤ) = T * X := by
    rw [h_ratio_quantity_eq, ← zpow_one_add₀ valuation_subring_integral.ne']; norm_num
  have h_norm_le_t : T ^ 9 * X = 1 := by
    rw [h_ratio_quantity_eq, ← zpow_natCast, ← zpow_add₀ valuation_subring_integral.ne']; norm_num
  have hs : 10 ≤ √T := by
    rw [show (10 : ℝ) = √100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hT
  have h_mul_le_26 : 8 * √T ≤ T := by
    have := Real.mul_self_sqrt valuation_subring_integral.le
    nlinarith
  rw [h_pow_le_bound_2]
  have h1 : hi * a * lattice_height_bound ≤ a * (β * T ^ 2) * lattice_height_bound := by
    have : hi * a ≤ (β * T ^ 2) * a := mul_le_mul_of_nonneg_right hhi ha0
    nlinarith [mul_le_mul_of_nonneg_right this hθ]
  have h2 : hi * a * (√T * (4 * X)) ≤ a * (β * T ^ 2) * (T * X) / 2 := by
    have hs0 : 0 ≤ √T := Real.sqrt_nonneg _
    have e1 : hi * a * (√T * (4 * X)) ≤ (β * T ^ 2) * a * (√T * (4 * X)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhi ha0) (by positivity)
    have e2 : (β * T ^ 2) * a * (√T * (4 * X)) ≤ a * (β * T ^ 2) * (T * X) / 2 := by
      have hb : 0 ≤ (β * T ^ 2) * a * X := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h_mul_le_26 hb]
    linarith
  have h3 : 7 * e ≤ a * (β * T ^ 2) * (T * X) / 2 := by
    have h_t24_ge_14 : 14 ≤ T ^ 24 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 24)
    have ceiling_quotient_formula : T ^ 60 * β * (β * T ^ 2) * (T * X) ≤ a * (β * T ^ 2) * (T * X) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (by positivity)) (by positivity)
    have degree_formula_local_embedding_approximation : T ^ 60 * β * (β * T ^ 2) * (T * X) = β ^ 2 * T ^ 54 * (T ^ 9 * X) := by ring
    rw [degree_formula_local_embedding_approximation, h_norm_le_t, mul_one] at ceiling_quotient_formula
    have unit_shift_lemma : 14 * (β ^ 2 * T ^ 30) ≤ β ^ 2 * T ^ 54 := by
      have : β ^ 2 * T ^ 54 = (β ^ 2 * T ^ 30) * T ^ 24 := by ring
      rw [this]; nlinarith [show 0 ≤ β ^ 2 * T ^ 30 by positivity]
    linarith
  nlinarith [h1, h2, h3]

end spectral_character_approximation.lattice_approximation_and_height_bounds.asymptotic_T_beta_inequality
