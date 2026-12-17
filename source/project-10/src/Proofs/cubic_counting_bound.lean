module

public import Proofs.weierstrass_discriminant_arithmetic

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

open valuation_height_bounds_4.abc_discriminant_gcd Real

private theorem discriminant_bound_implies {A B : ℤ} {X : ℝ} (h_main_bound_2 : no_high_power_divisibility A B)
    (hA : A ≠ 0) (hB : B ≠ 0) (hD : elliptic_curve_discriminant A B ≠ 0)
    (hN : (large_prime_factor_product A B : ℝ) ≤ X) (h_poly_ineq : X ^ 2 < ((|A| ^ 3 : ℤ) : ℝ)) :
    integer_point_in_box X (X ^ 2) A B := by
  refine ⟨h_main_bound_2, hA, hB, hD, hN, ?_⟩
  have h : ((|A| ^ 3 : ℤ) : ℝ) = ((A.natAbs ^ 3 : ℕ) : ℝ) := by
    push_cast [Nat.cast_natAbs]; rfl
  calc X ^ 2 ≤ ((A.natAbs ^ 3 : ℕ) : ℝ) := h ▸ h_poly_ineq.le
    _ ≤ max_cubic_quadratic A B := by exact_mod_cast le_max_left _ _

theorem main_theorem_cubic_counting_under_hypothesis : cubic_counting_under_hypothesis := by
  intro h_intro_23 C hC n X hX S hS
  have h_log_height_nonneg_2 : 0 < X := zero_lt_one.trans_le hX
  have h_poly_coeff_nonneg : ∀ q ∈ S, q.1 ≠ 0 := fun q hq h => by
    have := (hS q hq).2.2.2
    rw [h] at this
    norm_num at this
    nlinarith
  set ε : ℝ := 1 / ((n : ℝ) + 1)
  have d_off_diag_zero := h_intro_23 n X hX (S.filter fun q => q.2 = 0) fun q hq => by
    obtain ⟨hq, hB⟩ := Finset.mem_filter.mp hq
    exact ⟨(hS q hq).1, Or.inr hB, (hS q hq).2.1, (hS q hq).2.2.1⟩
  have weight_nonneg_x := hC n X (X ^ 2) hX (one_le_pow₀ hX) (S.filter fun q => ¬q.2 = 0) fun q hq => by
    obtain ⟨hq, hB⟩ := Finset.mem_filter.mp hq
    exact discriminant_bound_implies (hS q hq).1 (h_poly_coeff_nonneg q hq) hB (hS q hq).2.1 (hS q hq).2.2.1
      (hS q hq).2.2.2
  have house_pow_le_pow_house : X ^ ((1 : ℝ) / 2 + ε) ≤ X ^ ((2 : ℝ) / 3 + ε) :=
    rpow_le_rpow_of_exponent_le hX (by norm_num)
  have exponent_simplify : C n * X ^ (1 + ε) * (X ^ 2) ^ (-(1 : ℝ) / 6) = C n * X ^ ((2 : ℝ) / 3 + ε) := by
    rw [mul_assoc, ← rpow_natCast X 2, ← rpow_mul h_log_height_nonneg_2.le, ← rpow_add h_log_height_nonneg_2]
    congr 2
    push_cast
    ring
  rw [← Finset.card_filter_add_card_filter_not (s := S) fun q : ℤ × ℤ => q.2 = 0]
  push_cast
  calc _ ≤ (cubic_tower_bound n : ℝ) * X ^ ((1 : ℝ) / 2 + ε) + C n * X ^ ((2 : ℝ) / 3 + ε) :=
        add_le_add d_off_diag_zero (exponent_simplify ▸ weight_nonneg_x)
    _ ≤ _ := by
      rw [add_mul]
      gcongr

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic
