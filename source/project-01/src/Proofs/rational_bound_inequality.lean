module
public import Proofs.weierstrass_sequence_bounds

namespace valuation_height_bounds_3

open diophantine_approximation_height_bounds NumberField Real Module

private lemma denominator_positive_valuation_height_bounds_5 {x : ℝ} (hx : 0 ≤ x) : 0 < 1 / ((36 * x + 40) + 1) := by
  positivity

private lemma rational_upper_bound {x : ℝ} (hx : 0 ≤ x) : 1 / ((36 * x + 40) + 1) < 1 / 5 := by
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

private lemma m_bound_from_inequality {x M T L c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c)
    (h : (1 - 5 * (1 / ((36 * x + 40) + 1))) / 6 * M ≤
      (1 + 1 / ((36 * x + 40) + 1)) * (T + 8 + L) + c) :
    M ≤ (6 + 1 / (x + 1)) * (T + L) + (7 * c + 56) := by
  have hk : 0 < 36 * x + 40 + 1 := by positivity
  have hx1 : 0 < x + 1 := by positivity
  have hl : (36 * x + 40 + 1) * ((1 - 5 * (1 / ((36 * x + 40) + 1))) / 6 * M) =
      (6 * x + 6) * M := by
    field_simp
    ring
  have hr : (36 * x + 40 + 1) * ((1 + 1 / ((36 * x + 40) + 1)) * (T + 8 + L) + c) =
      (36 * x + 42) * (T + 8 + L) + (36 * x + 41) * c := by
    field_simp
    ring
  have hm := mul_le_mul_of_nonneg_left h hk.le
  rw [hl, hr] at hm
  have he : (6 + 1 / (x + 1)) * (T + L) = 6 * (6 * x + 7) * (T + L) / (6 * x + 6) := by
    field_simp
    ring
  rw [he, div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg hx hc]

private lemma log_1728_lt_eight : log 1728 < 8 := by
  rw [log_lt_iff_lt_exp (by norm_num)]
  have he : (2.7 : ℝ) < exp 1 := lt_trans (by norm_num) exp_one_gt_d9
  have z_sub_x_ne_zero : exp 8 = exp 1 ^ 8 := by
    rw [← exp_nat_mul]
    norm_num
  rw [z_sub_x_ne_zero]
  calc (1728 : ℝ) < 2.7 ^ 8 := by norm_num
    _ ≤ exp 1 ^ 8 := pow_le_pow_left₀ (by norm_num) he.le 8

public theorem four_hypotheses_imply_conclusion_d : four_hypotheses_imply_constant_bound_prop := by
  intro h_extra_37 h_local_bound_2 h_bound_43 h_intro_25 C hC
  have key : ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
        max (naive_height W) (ht (j_invariant_variant W) - log 1728) ≤
          (6 + 1 / ((m : ℝ) + 1)) * (conductor_height_valuation_height_bounds_5 W + log |(discr F : ℝ)| / d) +
            (7 * (C d (linear_formula_36m40 m) : ℝ) + 56) := by
    intro d m F _ _ hF W hW
    have hx : (0 : ℝ) ≤ m := m.cast_nonneg
    have hidx : ((linear_formula_36m40 m : ℕ) : ℝ) = 36 * (m : ℝ) + 40 := by
      simp [linear_formula_36m40]
    have hc_applied := hC d (linear_formula_36m40 m)
    rw [hidx] at hc_applied
    have hS := h_extra_37 d _ _ (denominator_positive_valuation_height_bounds_5 hx) (rational_upper_bound hx) hc_applied h_local_bound_2 h_bound_43 h_intro_25 F hF W hW
    exact m_bound_from_inequality hx (Nat.cast_nonneg _) hS
  constructor
  · intro d m F _ _ hF W hW
    have hb := key d m F hF W hW
    have hm := le_max_left (naive_height W) (ht (j_invariant_variant W) - log 1728)
    simp only [helper_C_seven_times_plus_seventy_two]
    push_cast
    linarith
  · intro d m F _ _ hF W hW
    have hb := key d m F hF W hW
    have hm := le_max_right (naive_height W) (ht (j_invariant_variant W) - log 1728)
    have hl := log_1728_lt_eight
    simp only [helper_C_seven_times_plus_seventy_two]
    push_cast
    linarith

end valuation_height_bounds_3
