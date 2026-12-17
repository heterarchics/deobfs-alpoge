module
public import Proofs.weierstrass_sequence_bounds

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds NumberField Real Module

private lemma real_inequality_bound_valuation_height_bounds_5_2 {n X T a D : ℝ} (hn : 0 ≤ n) (ha : 0 ≤ a) (hD : 0 ≤ D)
    (h : (1 - 5 * (1 / (36 * n + 40 + 1))) / 6 * X ≤
      (1 + 1 / (36 * n + 40 + 1)) * (T + 8) + a * (1 + D)) :
    X ≤ (6 + 1 / (n + 1)) * T + 56 + 7 * (a * (1 + D)) := by
  have hc : 0 < 36 * n + 41 := by linarith
  have hm : 0 < n + 1 := by linarith
  have e1 : (1 - 5 * (1 / (36 * n + 40 + 1))) / 6 = 6 * (n + 1) / (36 * n + 41) := by
    field_simp; ring
  have e2 : 1 + 1 / (36 * n + 40 + 1) = (36 * n + 42) / (36 * n + 41) := by
    field_simp; ring
  rw [e1, e2] at h
  have hk : 0 < (36 * n + 41) / (6 * (n + 1)) := by positivity
  have hmul := mul_le_mul_of_nonneg_left h hk.le
  have l1 : (36 * n + 41) / (6 * (n + 1)) * (6 * (n + 1) / (36 * n + 41) * X) = X := by
    field_simp
  have q_times_H1_times_exp_le_H1_pi : (36 * n + 41) / (6 * (n + 1)) *
      ((36 * n + 42) / (36 * n + 41) * (T + 8) + a * (1 + D)) =
        (6 + 1 / (n + 1)) * (T + 8) + (36 * n + 41) / (6 * (n + 1)) * (a * (1 + D)) := by
    field_simp; ring
  rw [l1, q_times_H1_times_exp_le_H1_pi] at hmul
  have h_ratio_bound_2 : (36 * n + 41) / (6 * (n + 1)) ≤ 7 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hp : 0 ≤ a * (1 + D) := by positivity
  have h_coeff_le : (36 * n + 41) / (6 * (n + 1)) * (a * (1 + D)) ≤ 7 * (a * (1 + D)) :=
    mul_le_mul_of_nonneg_right h_ratio_bound_2 hp
  have hδ : 1 / (n + 1) ≤ 1 := by rw [div_le_one hm]; linarith
  have z_sub_x_ne_zero : (6 + 1 / (n + 1)) * (T + 8) = (6 + 1 / (n + 1)) * T + 8 * (6 + 1 / (n + 1)) := by
    ring
  linarith

private lemma discriminant_log_nonneg_valuation_height_bounds_5 (F : Type) [Field F] [NumberField F] :
    0 ≤ log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h

private lemma log_1728_le_28 : log (1728 : ℝ) ≤ 28 := by
  have h1 : log (1728 : ℝ) ≤ log ((2 : ℝ) ^ 11) :=
    Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h1
  have h2 := Real.log_two_lt_d9
  push_cast at h1
  linarith

theorem main_result_is_four_hypotheses_imply_conclusion : four_hypotheses_imply_epsilon_bound_prop := by
  intro h_extra_32 h_param_8 global_height h_degenerate_bound A hA
  have key : ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
        max (naive_height W) (ht (j_invariant_variant W) - log 1728) ≤
          (6 + 1 / ((m : ℝ) + 1)) * conductor_height_valuation_height_bounds_5 W + 56 +
            7 * ((A d (linear_formula_36m40 m) : ℝ) * (1 + log |(discr F : ℝ)|)) := by
    intro d m F _ _ hd W hΔ
    have hidx : ((linear_formula_36m40 m : ℕ) : ℝ) = 36 * (m : ℝ) + 40 := by
      simp only [linear_formula_36m40]; push_cast; ring
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hε0 : (0 : ℝ) < 1 / ((linear_formula_36m40 m : ℝ) + 1) := by rw [hidx]; positivity
    have epsilon_minus_one_mem : 1 / ((linear_formula_36m40 m : ℝ) + 1) < 1 / 5 := by
      rw [hidx, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h := h_extra_32 d _ _ hε0 epsilon_minus_one_mem (hA d (linear_formula_36m40 m)) h_param_8 global_height h_degenerate_bound F hd W hΔ
    rw [hidx] at h
    exact real_inequality_bound_valuation_height_bounds_5_2 hm (Nat.cast_nonneg _) (discriminant_log_nonneg_valuation_height_bounds_5 F) h
  have hfin : ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
        max (naive_height W) (ht (j_invariant_variant W) - log 1728) + log 1728 ≤
          (6 + 1 / ((m : ℝ) + 1)) * conductor_height_valuation_height_bounds_5 W +
            (helper_A_seven_times_plus_twelve A d m : ℝ) * (1 + log |(discr F : ℝ)|) := by
    intro d m F _ _ hd W hΔ
    have hk := key d m F hd W hΔ
    have hD := discriminant_log_nonneg_valuation_height_bounds_5 F
    have hl := log_1728_le_28
    simp only [helper_A_seven_times_plus_twelve]
    push_cast
    have e : 7 * ((A d (linear_formula_36m40 m) : ℝ) + 12) * (1 + log |(discr F : ℝ)|) =
        7 * ((A d (linear_formula_36m40 m) : ℝ) * (1 + log |(discr F : ℝ)|)) + 84 +
          84 * log |(discr F : ℝ)| := by ring
    rw [e]
    linarith
  have nonvanishing_log_representation : 0 ≤ log (1728 : ℝ) := Real.log_nonneg (by norm_num)
  refine ⟨fun d m F _ _ hd W hΔ => ?_, fun d m F _ _ hd W hΔ => ?_⟩
  · have := hfin d m F hd W hΔ
    have := le_max_left (naive_height W) (ht (j_invariant_variant W) - log 1728)
    linarith
  · have := hfin d m F hd W hΔ
    have := le_max_right (naive_height W) (ht (j_invariant_variant W) - log 1728)
    linarith

end valuation_height_bounds_4
