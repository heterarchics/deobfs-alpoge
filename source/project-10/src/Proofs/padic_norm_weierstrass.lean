module
public import Proofs.p_adic_curve_covering

@[expose] public section

namespace valuation_height_bounds_4

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private lemma p_adic_norm_add_lt_one {a b : ℚ_[p]} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a + b‖ < 1 :=
  (Padic.nonarchimedean a b).trans_lt (max_lt ha hb)

private lemma padic_sub_norm_strict {a b : ℚ_[p]} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a - b‖ < 1 :=
  sub_eq_add_neg a b ▸ p_adic_norm_add_lt_one ha (by rwa [norm_neg])

private lemma padic_mul_norm_strict {a b : ℚ_[p]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ < 1) : ‖a * b‖ < 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg b) ha).trans_lt hb

private lemma p_adic_norm_mul_le_one {a b : ℚ_[p]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg b) ha).trans hb

private lemma p_adic_norm_nat_le_one (n : ℕ) : ‖(n : ℚ_[p])‖ ≤ 1 := by
  simpa using Padic.norm_int_le_one (p := p) n

private lemma p_adic_norm_sq_lt_one {a : ℚ_[p]} (ha : ‖a‖ < 1) : ‖a ^ 2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg a) ha two_ne_zero

private lemma weierstrass_equation_base_change_p_adic (W : WeierstrassCurve ℤ_[p]) (x y : ℚ_[p]) :
    (W.baseChange ℚ_[p]).toAffine.Equation x y ↔
      y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ := by
  simp [Affine.equation_iff, baseChange, PadicInt.algebraMap_apply]

theorem norm_preservation_on_curve : norm_preservation_property := by
  intro p _ W x₀ y₀ x y h₀ h hs hX
  rw [weierstrass_equation_base_change_p_adic] at h₀ h
  obtain ⟨hx₀, pair_weight_measure_pos, h_nonzero_4⟩ := hs
  have h₁ : ‖(W.a₁ : ℚ_[p])‖ ≤ 1 := W.a₁.norm_le_one
  have h₂ : ‖(W.a₂ : ℚ_[p])‖ ≤ 1 := W.a₂.norm_le_one
  have hA : ‖(W.a₂ : ℚ_[p]) + 3 * x₀‖ ≤ 1 :=
    (Padic.nonarchimedean _ _).trans (max_le h₂ (p_adic_norm_mul_le_one (p_adic_norm_nat_le_one 3) hx₀))
  have hc : ‖(W.a₁ : ℚ_[p]) * (x - x₀) + (2 * y₀ + W.a₁ * x₀ + W.a₃)‖ < 1 :=
    p_adic_norm_add_lt_one (padic_mul_norm_strict h₁ hX) pair_weight_measure_pos
  have hY : ‖y - y₀‖ < 1 := by
    by_contra hY
    replace hY := not_lt.1 hY
    have hsum : ‖y - y₀ + (W.a₁ * (x - x₀) + (2 * y₀ + W.a₁ * x₀ + W.a₃))‖ = ‖y - y₀‖ := by
      rw [Padic.add_eq_max_of_ne (hc.trans_le hY).ne', max_eq_left (hc.trans_le hY).le]
    have hrhs : ‖(x - x₀) * ((x - x₀) ^ 2 + (W.a₂ + 3 * x₀) * (x - x₀) -
        (W.a₁ * y₀ - (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄)))‖ < 1 := by
      rw [mul_comm]
      exact padic_mul_norm_strict
        (padic_sub_norm_strict (p_adic_norm_add_lt_one (p_adic_norm_sq_lt_one hX) (padic_mul_norm_strict hA hX)) h_nonzero_4).le hX
    have hlhs : (y - y₀) * (y - y₀ + (W.a₁ * (x - x₀) + (2 * y₀ + W.a₁ * x₀ + W.a₃))) =
        (x - x₀) * ((x - x₀) ^ 2 + (W.a₂ + 3 * x₀) * (x - x₀) -
          (W.a₁ * y₀ - (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄))) := by
      linear_combination h - h₀
    rw [← hlhs, norm_mul, hsum] at hrhs
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [← sub_add_cancel x x₀]
    exact (Padic.nonarchimedean _ _).trans (max_le hX.le hx₀)
  · rw [show 2 * y + W.a₁ * x + W.a₃ =
        (2 * y₀ + W.a₁ * x₀ + W.a₃) + (2 * (y - y₀) + W.a₁ * (x - x₀)) by ring]
    exact p_adic_norm_add_lt_one pair_weight_measure_pos
      (p_adic_norm_add_lt_one (padic_mul_norm_strict (p_adic_norm_nat_le_one 2) hY) (padic_mul_norm_strict h₁ hX))
  · rw [show W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) =
        (W.a₁ * y₀ - (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄)) + (W.a₁ * (y - y₀) -
          2 * ((W.a₂ + 3 * x₀) * (x - x₀)) - 3 * (x - x₀) ^ 2) by ring]
    refine p_adic_norm_add_lt_one h_nonzero_4 (padic_sub_norm_strict (padic_sub_norm_strict (padic_mul_norm_strict h₁ hY) ?_) ?_)
    · exact padic_mul_norm_strict (p_adic_norm_nat_le_one 2) (padic_mul_norm_strict hA hX)
    · exact padic_mul_norm_strict (p_adic_norm_nat_le_one 3) (p_adic_norm_sq_lt_one hX)

end valuation_height_bounds_4
