module
public import Proofs.cubic_height_threshold_bounds

@[expose] public section

namespace valuation_height_bounds_4

open Real WeierstrassCurve

private theorem log_two_le_height_bound (A B : ℤ) : Real.log 2 ≤ log_height_bound_valuation_height_bounds_5_3 A B :=
  Real.log_le_log (by norm_num) (le_max_right _ _)

private theorem sum_logs_nonneg (S : Finset ℕ) : 0 ≤ ∑ p ∈ S, Real.log p :=
  Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p

private theorem naive_height_bound_valuation_height_bounds_5 {c : ℝ}
    (hc : prop_log_height_bound c) {A B : ℤ} (hd : elliptic_curve_discriminant A B ≠ 0) (S : Finset ℕ)
    (Q : elliptic_curve_points_type A B) (hQ : point_prime_factors_in_set S Q) :
    Q.naiveHeight ≤ c * (1 + log_height_bound_valuation_height_bounds_5_3 A B + ∑ p ∈ S, Real.log p) := by
  cases Q with
  | zero => exact hQ.elim
  | some x y h =>
    have q_exists : y ^ 2 = x ^ 3 + A * x + B := by
      have h1 := (Affine.equation_iff x y).mp h.1
      simpa [weierstrass_curve_from_int] using h1
    rw [Affine.Point.naiveHeight_eq_logHeight₁]
    simpa [Affine.Point.xRep] using hc A B hd S x y q_exists hQ

theorem combined_height_bound_valuation_height_bounds_5 : prop_height_bound_combined := by
  intro c D hH approx_spec_factorization hSup h_intro_var_30 A B hd hR P hP S n hn
  obtain ⟨hD0, hL⟩ := h_intro_var_30
  have hD : (0 : ℝ) < D := one_div_pos.mp hD0
  set J := log_height_bound_valuation_height_bounds_5_3 A B
  set s := ∑ p ∈ S, Real.log p
  have length_le_diam : Real.log 2 ≤ J := log_two_le_height_bound A B
  have nonvanishing_log_representation : (2 : ℝ) / 3 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have two_thirds_lt_j : (2 : ℝ) / 3 < J := lt_of_lt_of_le nonvanishing_log_representation length_le_diam
  have left_kernel_of_one_minus_eps : 0 < J := by linarith
  have hs : 0 ≤ s := sum_logs_nonneg S
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hX : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
  have z_sub_x_ne_zero : ((base_exponent_eight : ℕ) : ℝ) = 8 := by norm_num [base_exponent_eight]
  have vec_dot_prop : canonical_height_valuation_height_bounds_5_3 (n • P) = (n : ℝ) ^ 2 * canonical_height_valuation_height_bounds_5_3 P := hH.2.1 A B hd P n
  have ideal_restriction_norm_bound : 1 / (D : ℝ) * J ≤ canonical_height_valuation_height_bounds_5_3 P := hL A B hd hR P hP
  have h_approx_bound_7 : canonical_height_valuation_height_bounds_5_3 (n • P) ≤ (n • P).naiveHeight + 8 * J := by
    have := (abs_le.mp (approx_spec_factorization A B hd (n • P))).2
    rw [z_sub_x_ne_zero] at this
    linarith
  have h_naive_height_bound := naive_height_bound_valuation_height_bounds_5 hSup hd S (n • P) hn
  have h3 : (n : ℝ) ^ 2 * (1 / (D : ℝ) * J) ≤ (n : ℝ) ^ 2 * canonical_height_valuation_height_bounds_5_3 P :=
    mul_le_mul_of_nonneg_left ideal_restriction_norm_bound hX
  have log_bound_2 : (n : ℝ) ^ 2 * J ≤ D * (2 * c * (1 + J + s) + 8 * J) := by
    have he : (n : ℝ) ^ 2 * (1 / (D : ℝ) * J) = (n : ℝ) ^ 2 * J / D := by
      field_simp
    rw [he, div_le_iff₀ hD] at h3
    nlinarith
  have v_le_bound_expr : 2 * c * (1 + J + s) + 8 * J ≤ (7 * c + 8) * (J + s) := by
    nlinarith [mul_nonneg hc hs, mul_le_mul_of_nonneg_left two_thirds_lt_j.le hc]
  have hgoal : ((7 * c + 8 : ℝ)) * D * (1 + s / J) = (7 * c + 8) * D * (J + s) / J := by
    field_simp
  push_cast
  rw [z_sub_x_ne_zero, hgoal, le_div_iff₀ left_kernel_of_one_minus_eps]
  nlinarith [mul_le_mul_of_nonneg_left v_le_bound_expr hD.le]

end valuation_height_bounds_4
