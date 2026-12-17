module
public import Proofs.cubic_height_threshold_bounds

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real WeierstrassCurve

private theorem log_height_bound_is_positive (A B : ℤ) : 0 < log_height_bound_valuation_height_bounds_5_3 A B :=
  Real.log_pos (lt_of_lt_of_le (by norm_num) (le_max_right _ _))

private theorem log_max_lower_bound_conductor (A B : ℤ) :
    Real.log (max (max |(A : ℝ)| |(B : ℝ)|) 2) ≤ log_height_bound_valuation_height_bounds_5_3 A B := by
  unfold log_height_bound_valuation_height_bounds_5_3
  apply Real.log_le_log (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
  have hA : |(A : ℝ)| ≤ |(A : ℝ)| ^ 3 := by
    rcases eq_or_ne A 0 with rfl | hA
    · simp
    · have h1 : (1 : ℝ) ≤ |(A : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hA
      have h2 : (1 : ℝ) ≤ |(A : ℝ)| ^ 2 := one_le_pow₀ h1
      nlinarith [abs_nonneg (A : ℝ)]
  have hB : |(B : ℝ)| ≤ (B : ℝ) ^ 2 := by
    rcases eq_or_ne B 0 with rfl | hB
    · simp
    · have h1 : (1 : ℝ) ≤ |(B : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hB
      rw [← sq_abs]
      nlinarith
  exact max_le_max (max_le_max hA hB) le_rfl

private theorem rational_square_is_integer_valuation_height_bounds_5 {q : ℚ} {m : ℤ} (h : q ^ 2 = m) :
    ∃ k : ℤ, q = k := by
  have hden : q.den ^ 2 = 1 := by
    rw [← Rat.den_pow, h]
    simp
  have h1 : q.den = 1 := by
    simpa using hden
  exact ⟨q.num, ((Rat.den_eq_one_iff q).1 h1).symm⟩

private theorem affine_weierstrass_equation {A B : ℤ} {x y : ℚ}
    (h : (weierstrass_curve_from_int A B).toAffine.Nonsingular x y) : y ^ 2 = x ^ 3 + A * x + B := by
  have h' := (Affine.equation_iff x y).1 h.1
  simpa [weierstrass_curve_from_int] using h'

private theorem naive_height_of_integral_point {A B X : ℤ} {y : ℚ}
    (h : (weierstrass_curve_from_int A B).toAffine.Nonsingular (X : ℚ) y) :
    (Affine.Point.some (X : ℚ) y h : elliptic_curve_points_type A B).naiveHeight =
      Real.log (max |(X : ℝ)| 1) := by
  rw [Affine.Point.naiveHeight_eq_logHeight₁]
  simp [Affine.Point.xRep, Rat.logHeight₁_eq_log_max]

private theorem height_upper_bound_by_conductor {c : ℕ} {C : ℝ} (hc : elliptic_curve_height_bound_property c)
    (hC : height_approximation_bound_valuation_height_bounds_5 C) {A B : ℤ} (hD : elliptic_curve_discriminant A B ≠ 0) (Q : elliptic_curve_points_type A B)
    (hQ : is_integer_point Q) :
    canonical_height_valuation_height_bounds_5_3 Q ≤ ((c : ℝ) + C) * log_height_bound_valuation_height_bounds_5_3 A B := by
  have h_approx_bound_7 := (abs_le.1 (hC A B hD Q)).2
  have h_naive_height_bound : Q.naiveHeight ≤ (c : ℝ) * log_height_bound_valuation_height_bounds_5_3 A B := by
    cases Q with
    | zero => exact hQ.elim
    | some x y h =>
      obtain ⟨X, rfl⟩ := hQ
      obtain ⟨Y, rfl⟩ := rational_square_is_integer_valuation_height_bounds_5 (m := X ^ 3 + A * X + B)
        (by rw [affine_weierstrass_equation h]; push_cast; ring)
      have hYX : Y ^ 2 = X ^ 3 + A * X + B := by exact_mod_cast affine_weierstrass_equation h
      rw [naive_height_of_integral_point]
      have hL := hc A B X Y hD hYX _ (le_max_left _ _) (le_max_right _ _)
      calc Real.log (max |(X : ℝ)| 1) ≤ c * Real.log (max (max |(A : ℝ)| |(B : ℝ)|) 2) := hL
        _ ≤ (c : ℝ) * log_height_bound_valuation_height_bounds_5_3 A B :=
          mul_le_mul_of_nonneg_left (log_max_lower_bound_conductor A B) (Nat.cast_nonneg _)
  linarith

theorem main_theorem_instance_valuation_height_bounds_5_4 : prop_height_bound_from_density := by
  intro c D hH approx_spec_factorization h_intro_var_30 hHL A B hD hR P hP n hn
  obtain ⟨hc, next_witness⟩ := h_intro_var_30
  have discriminant_pos : (0 : ℝ) < D := one_div_pos.mp hc
  have left_kernel_of_one_minus_eps := log_height_bound_is_positive A B
  have h1 := next_witness A B hD hR P hP
  have h2 := hH.2.1 A B hD P n
  have h3 := height_upper_bound_by_conductor hHL approx_spec_factorization hD (n • P) hn
  have h4 : ((n : ℝ) ^ 2 * (1 / (D : ℝ))) * log_height_bound_valuation_height_bounds_5_3 A B ≤
      ((c : ℝ) + base_exponent_eight) * log_height_bound_valuation_height_bounds_5_3 A B :=
    calc ((n : ℝ) ^ 2 * (1 / (D : ℝ))) * log_height_bound_valuation_height_bounds_5_3 A B
        = (n : ℝ) ^ 2 * (1 / (D : ℝ) * log_height_bound_valuation_height_bounds_5_3 A B) := by ring
      _ ≤ (n : ℝ) ^ 2 * canonical_height_valuation_height_bounds_5_3 P := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = canonical_height_valuation_height_bounds_5_3 (n • P) := h2.symm
      _ ≤ ((c : ℝ) + base_exponent_eight) * log_height_bound_valuation_height_bounds_5_3 A B := h3
  have h5 : (n : ℝ) ^ 2 ≤ ((c : ℝ) + base_exponent_eight) * D := by
    have reduction_coordinate_height_dichotomy := le_of_mul_le_mul_right h4 left_kernel_of_one_minus_eps
    rwa [← div_eq_mul_one_div, div_le_iff₀ discriminant_pos] at reduction_coordinate_height_dichotomy
  have h7 : (n.natAbs : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [Nat.cast_natAbs]
    exact_mod_cast Int.natAbs_le_self_sq n
  have eval_sum_result : (n.natAbs : ℝ) ≤ (((c + base_exponent_eight) * D : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast eval_sum_result

end valuation_height_bounds_4
