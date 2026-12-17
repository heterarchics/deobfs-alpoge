module

public import Proofs.p_adic_curve_covering

@[expose] public section

namespace valuation_height_bounds_4

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private theorem p_adic_norm_add_le {a b : ℚ_[p]} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) :
    ‖a + b‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)

private theorem p_adic_norm_sub_le {a b : ℚ_[p]} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) :
    ‖a - b‖ ≤ r := by
  rw [sub_eq_add_neg]
  exact p_adic_norm_add_le ha (by rwa [norm_neg])

private theorem p_adic_norm_add_lt {a b : ℚ_[p]} {r : ℝ} (ha : ‖a‖ < r) (hb : ‖b‖ < r) :
    ‖a + b‖ < r :=
  (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt ha hb)

private theorem p_adic_norm_sub_lt {a b : ℚ_[p]} {r : ℝ} (ha : ‖a‖ < r) (hb : ‖b‖ < r) :
    ‖a - b‖ < r := by
  rw [sub_eq_add_neg]
  exact p_adic_norm_add_lt ha (by rwa [norm_neg])

private theorem padic_mul_norm_strict {a b : ℚ_[p]} (ha : ‖a‖ < 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ < 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg a) hb).trans_lt ha

private theorem p_adic_norm_dvd_lt_one {a : ℤ_[p]} (ha : (p : ℤ_[p]) ^ 1 ∣ a) : ‖(a : ℚ_[p])‖ < 1 := by
  rwa [PadicInt.padic_norm_e_of_padicInt, PadicInt.norm_lt_one_iff_dvd, ← pow_one (p : ℤ_[p])]

theorem unit_disk_membership_valuation_height_bounds_5_2 : unit_disk_membership_valuation_height_bounds_5_3 := by
  intro p _ W x y hW he ⟨hx, hF, hG⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := hW
  replace h₁ := p_adic_norm_dvd_lt_one h₁
  replace h₂ := p_adic_norm_dvd_lt_one h₂
  replace h₃ := p_adic_norm_dvd_lt_one h₃
  replace h₄ := p_adic_norm_dvd_lt_one h₄
  replace h₆ := p_adic_norm_dvd_lt_one h₆
  rw [Affine.equation_iff] at he
  simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, PadicInt.algebraMap_apply] at he
  have hy2 : y ^ 2 = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ - W.a₁ * x * y - W.a₃ * y := by
    linear_combination he
  have hxn : ∀ n : ℕ, ‖x ^ n‖ ≤ 1 := fun n => by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg x) hx
  have hy : ‖y‖ ≤ 1 := by
    by_contra! hy
    have hle : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → ‖a‖ ≤ ‖y‖ := fun a ha => ha.trans hy.le
    have hsq : ‖y ^ 2‖ ≤ ‖y‖ := by
      rw [hy2]
      refine p_adic_norm_sub_le (p_adic_norm_sub_le (p_adic_norm_add_le (p_adic_norm_add_le
        (p_adic_norm_add_le (hle _ (hxn 3)) (hle _ (padic_mul_norm_strict h₂ (hxn 2)).le))
        (hle _ (padic_mul_norm_strict h₄ hx).le)) (hle _ h₆.le)) ?_) ?_
      · rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg y) (padic_mul_norm_strict h₁ hx).le
      · rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg y) h₃.le
    rw [norm_pow] at hsq
    nlinarith
  have hx1 : ‖x‖ < 1 := by
    by_contra! hx1
    have hxe : ‖x‖ = 1 := le_antisymm hx hx1
    have hd : ‖x ^ 3 - y ^ 2‖ < 1 := by
      rw [show x ^ 3 - y ^ 2 = W.a₁ * x * y + W.a₃ * y - W.a₂ * x ^ 2 - W.a₄ * x - W.a₆ by
        linear_combination -he]
      exact p_adic_norm_sub_lt (p_adic_norm_sub_lt (p_adic_norm_sub_lt (p_adic_norm_add_lt
        (padic_mul_norm_strict (padic_mul_norm_strict h₁ hx) hy) (padic_mul_norm_strict h₃ hy))
        (padic_mul_norm_strict h₂ (hxn 2))) (padic_mul_norm_strict h₄ hx)) h₆
    have hy1 : 1 ≤ ‖y‖ := by
      by_contra! hy1
      have h := p_adic_norm_add_lt hd (padic_mul_norm_strict hy1 hy)
      rw [← pow_two, sub_add_cancel, norm_pow, hxe, one_pow] at h
      exact h.false
    have h2 : ‖(2 : ℚ_[p])‖ < 1 := by
      have h : ‖2 * y‖ < 1 := by
        rw [show 2 * y = 2 * y + W.a₁ * x + W.a₃ - W.a₁ * x - W.a₃ by ring]
        exact p_adic_norm_sub_lt (p_adic_norm_sub_lt hF (padic_mul_norm_strict h₁ hx)) h₃
      rw [norm_mul] at h
      nlinarith [norm_nonneg (2 : ℚ_[p])]
    have h3 : ‖(3 : ℚ_[p])‖ < 1 := by
      have h : ‖3 * x ^ 2‖ < 1 := by
        rw [show 3 * x ^ 2 = W.a₁ * y - 2 * W.a₂ * x - W.a₄ -
          (W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)) by ring]
        exact p_adic_norm_sub_lt (p_adic_norm_sub_lt (p_adic_norm_sub_lt (padic_mul_norm_strict h₁ hy)
          (padic_mul_norm_strict (padic_mul_norm_strict h2 h₂.le) hx)) h₄) hG
      rwa [norm_mul, norm_pow, hxe, one_pow, mul_one] at h
    have h := p_adic_norm_sub_lt h3 h2
    norm_num at h
  refine ⟨hx1, ?_⟩
  have hx3 : ‖x ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg x) hx1 three_ne_zero
  have hsq : ‖y ^ 2‖ < 1 := by
    rw [hy2]
    exact p_adic_norm_sub_lt (p_adic_norm_sub_lt (p_adic_norm_add_lt (p_adic_norm_add_lt
      (p_adic_norm_add_lt hx3 (padic_mul_norm_strict h₂ (hxn 2))) (padic_mul_norm_strict h₄ hx)) h₆)
      (padic_mul_norm_strict (padic_mul_norm_strict h₁ hx) hy)) (padic_mul_norm_strict h₃ hy)
  rw [norm_pow] at hsq
  nlinarith [norm_nonneg y]

end valuation_height_bounds_4
