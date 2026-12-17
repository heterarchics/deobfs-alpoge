module
public import Proofs.theta_series_gaussian_bound

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open Real UpperHalfPlane valuation_height_bounds_4

namespace inverse_sqrt_bound

private lemma inv_sqrt_bound {p y : ℝ} (hp : 0 < p) (hy : 0 < y) :
    1 / √(2 * π * y / (48 * p)) ≤ 5 * √(p / y) := by
  have hβ : 0 < 2 * π * y / (48 * p) := by positivity
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hβ), show (5 : ℝ) = √25 by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], ← Real.sqrt_mul (by norm_num),
    ← Real.sqrt_mul (by positivity), show (1 : ℝ) = √1 from Real.sqrt_one.symm]
  apply Real.sqrt_le_sqrt
  rw [show 25 * (p / y) * (2 * π * y / (48 * p)) = 25 * π / 24 by field_simp; ring]
  nlinarith [Real.pi_gt_three]

end inverse_sqrt_bound

open inverse_sqrt_bound in
theorem chain_to_sum_sq_bound_conclusion : inverse_sqrt_bound := by
  intro prime_ideal_preserved h_bilinear_bound_2 h_val_implication p _ c τ hp hτ
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hy : 0 < τ.im := τ.im_pos
  set β := 2 * π * τ.im / (48 * p) with h_degree_bound_19
  have hβ : 0 < β := by positivity
  have h1 := prime_ideal_preserved p c τ
  have h2 := h_bilinear_bound_2 p c τ hp hτ
  have h3 := h_val_implication c β hβ
  rw [show 2 * β = 4 * π * τ.im / (48 * p) by rw [h_degree_bound_19]; ring] at h3
  have h4 := inv_sqrt_bound hp0 hy
  have hS1 : 0 ≤ ∑ x : ZMod p, ‖theta_series_component c τ x‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hS2 : 0 ≤ ∑ x : ZMod p, ‖theta_series_component c τ x‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have hs : 0 ≤ √(p / τ.im) := Real.sqrt_nonneg _
  have hi : 0 ≤ 1 / √β := by positivity
  calc (∑ x : ZMod p, ‖theta_series_component c τ x‖) ^ 2 ≤ theta_series_bound_modular_forms_eisenstein_galois c β ^ 2 := pow_le_pow_left₀ hS1 h1 2
    _ ≤ 4 * (1 + 1 / √β) * (2 * ∑ x : ZMod p, ‖theta_series_component c τ x‖ ^ 2) :=
        h3.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ ≤ 100 * (1 + √(p / τ.im)) * ∑ x : ZMod p, ‖theta_series_component c τ x‖ ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_right h4 hS2]

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
