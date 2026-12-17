module
public import Mathlib

@[expose] public section

noncomputable section
namespace spectral_character_approximation.sieve_bootstrap_existence.log_power_growth_bounds

theorem log_poly_dominated_by_linear (k : ℕ) (a b : ℝ) : ∃ N : ℝ, ∀ y : ℝ, N ≤ y → a * Real.log y ^ k + b ≤ y := by
  have hc : (0 : ℝ) < 1 / (2 * (|a| + 1)) := by positivity
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 ((Real.isLittleO_pow_log_id_atTop (n := k)).bound hc)
  refine ⟨max N₁ (max (2 * |b|) 0), fun y hy => ?_⟩
  have hy0 : 0 ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hy
  have hb : 2 * |b| ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hy
  have h1 := hN₁ y (le_trans (le_max_left _ _) hy)
  simp only [Real.norm_eq_abs, id_eq, abs_of_nonneg hy0] at h1
  have h2 : a * Real.log y ^ k ≤ |a| * |Real.log y ^ k| := by
    rw [← abs_mul]; exact le_abs_self _
  have h3 : |a| * |Real.log y ^ k| ≤ |a| * (1 / (2 * (|a| + 1)) * y) :=
    mul_le_mul_of_nonneg_left h1 (abs_nonneg a)
  have hac : |a| * (1 / (2 * (|a| + 1))) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
  have h4 : |a| * (1 / (2 * (|a| + 1)) * y) ≤ 1 / 2 * y := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hac hy0
  linarith [le_abs_self b]

theorem log_pow_le_x_pow_exists_threshold (ϑ : ℝ) (h_threshold_pos : 0 < ϑ) (k : ℕ) (a b : ℝ) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → a * Real.log x ^ k + b ≤ x ^ ϑ := by
  obtain ⟨N, hN⟩ := log_poly_dominated_by_linear k (a / ϑ ^ k) b
  have hN1 : (0 : ℝ) ≤ max N 1 := le_trans zero_le_one (le_max_right N 1)
  refine ⟨max 1 ((max N 1) ^ ϑ⁻¹), fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hx0 : 0 < x := by linarith
  have hy : N ≤ x ^ ϑ := by
    have h1 : (max N 1) ^ ϑ⁻¹ ≤ x := le_trans (le_max_right _ _) hx
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hN1 _) h1 h_threshold_pos.le
    rw [Real.rpow_inv_rpow hN1 h_threshold_pos.ne'] at h2
    exact le_trans (le_max_left _ _) h2
  have h := hN _ hy
  rw [Real.log_rpow hx0, mul_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ h_threshold_pos.ne')] at h
  exact h

theorem pow_le_pow_of_exponent_bound {x T : ℝ} {c : ℕ} (hx : 1 ≤ x) (hT : x ^ c ≤ T) {r α : ℝ} (hr : 0 ≤ r)
    (hα : α ≤ c * r) : x ^ α ≤ T ^ r :=
  calc x ^ α ≤ x ^ ((c : ℝ) * r) := Real.rpow_le_rpow_of_exponent_le hx hα
    _ = (x ^ c) ^ r := Real.rpow_natCast_mul (by linarith) c r
    _ ≤ T ^ r := Real.rpow_le_rpow (pow_nonneg (by linarith) c) hT hr

theorem nat_pow_le_real_pow_of_exponent_bound {x T : ℝ} {c : ℕ} (hx : 1 ≤ x) (hT : x ^ c ≤ T) {r : ℝ} {k : ℕ} (hr : 0 ≤ r)
    (hk : (k : ℝ) ≤ c * r) : x ^ k ≤ T ^ r := by
  rw [← Real.rpow_natCast]; exact pow_le_pow_of_exponent_bound hx hT hr hk

theorem neg_pow_ineq_from_bound {x T : ℝ} {c : ℕ} (hx : 1 ≤ x) (hT : x ^ c ≤ T) {r α : ℝ} (hr : 0 ≤ r)
    (hα : α ≤ c * r) : T ^ (-r) ≤ x ^ (-α) := by
  have hx0 : 0 < x := by linarith
  have valuation_subring_integral : 0 ≤ T := le_trans (pow_nonneg hx0.le c) hT
  rw [Real.rpow_neg valuation_subring_integral, Real.rpow_neg hx0.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hx0 α) (pow_le_pow_of_exponent_bound hx hT hr hα)

theorem complex_bound_log_sq_dominates (c₂ CP ϑ : ℝ) (h_threshold_pos : 0 < ϑ) : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) → ∀ m G e₀ : ℕ, m ≤ n →
      (G : ℝ) ≤ 2 * (4 * c₂ / Real.log 2) * Real.log n + 2 → (e₀ : ℝ) ≤ CP * n * Real.log n →
      ((e₀ + (G + 1) * m : ℕ) : ℝ) ≤ n * Real.log x ^ 2 := by
  refine ⟨max 1 (Real.exp (max CP 0 + |2 * (4 * c₂ / Real.log 2)| + 3)),
    fun x hx n hxn hnx m G e₀ hmn hG he₀ => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hx0 : 0 < x := by linarith
  have omega1_relation : 0 ≤ max CP 0 := le_max_right _ _
  have transition_matrix_existence : 0 ≤ |2 * (4 * c₂ / Real.log 2)| := abs_nonneg _
  have hL : max CP 0 + |2 * (4 * c₂ / Real.log 2)| + 3 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]; exact le_trans (le_max_right _ _) hx
  have hn1 : (1 : ℝ) ≤ n := le_trans (Real.one_le_rpow hx1 h_threshold_pos.le) hxn
  have h_dioph_approx_cond : (n : ℝ) ≤ x := le_trans hnx (by
    calc x ^ (0.95 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = x := Real.rpow_one x)
  have log_nonneg_6 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hln : Real.log n ≤ Real.log x := Real.log_le_log (by linarith) h_dioph_approx_cond
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := by linarith
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have he : (e₀ : ℝ) ≤ max CP 0 * n * Real.log x :=
    calc (e₀ : ℝ) ≤ CP * n * Real.log n := he₀
      _ ≤ max CP 0 * n * Real.log n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) quadratic_form_real_part_nonnegativity) log_nonneg_6
      _ ≤ max CP 0 * n * Real.log x := mul_le_mul_of_nonneg_left hln (mul_nonneg omega1_relation quadratic_form_real_part_nonnegativity)
  have exists_compatible_beta : 2 * (4 * c₂ / Real.log 2) * Real.log n ≤ |2 * (4 * c₂ / Real.log 2)| * Real.log x :=
    le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) log_nonneg_6) (mul_le_mul_of_nonneg_left hln transition_matrix_existence)
  have hG' : (G : ℝ) + 1 ≤ |2 * (4 * c₂ / Real.log 2)| * Real.log x + 3 := by linarith
  have measurable_g : ((G : ℝ) + 1) * m ≤ (|2 * (4 * c₂ / Real.log 2)| * Real.log x + 3) * n :=
    mul_le_mul hG' hmn' (Nat.cast_nonneg _) (by nlinarith)
  have h_reg_cond := mul_le_mul_of_nonneg_right hL (show 0 ≤ Real.log x by linarith)
  have hq : max CP 0 * Real.log x + |2 * (4 * c₂ / Real.log 2)| * Real.log x + 3 ≤ Real.log x ^ 2 := by
    nlinarith
  have ext_implies_cohomological_dimension_growth_bound := mul_le_mul_of_nonneg_left hq quadratic_form_real_part_nonnegativity
  push_cast
  nlinarith

end spectral_character_approximation.sieve_bootstrap_existence.log_power_growth_bounds

