module
public import Proofs.height_bound_implication

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real

private def tower_double_exp_valuation_height_bounds_5 (k : ℕ) : ℕ := 2 ^ 2 ^ k

private lemma security_parameter_equals_iterated_power_160 : security_parameter_bound = tower_double_exp_valuation_height_bounds_5 160 := rfl

private lemma tower_exponent_bound_equals_iterated_power : tower_exponent_bound_valuation_height_bounds_5_2 = tower_double_exp_valuation_height_bounds_5 2170 := rfl

private lemma iterated_power_of_two_lower_bound_16 {k : ℕ} (hk : 4 ≤ k) : 2 ^ 16 ≤ tower_double_exp_valuation_height_bounds_5 k := by
  unfold tower_double_exp_valuation_height_bounds_5
  have h : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  calc (2 : ℕ) ^ 16 = 2 ^ 2 ^ 4 := by norm_num
    _ ≤ 2 ^ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h

private lemma log_squared_lower_bound_80 {p : ℕ} (hp : 2 ^ 16 ≤ p) : (80 : ℝ) ≤ log p ^ 2 := by
  have hp' : ((2 : ℝ) ^ 16) ≤ (p : ℝ) := by exact_mod_cast hp
  have nonvanishing_log_representation : 16 * log 2 ≤ log p := by
    calc 16 * log 2 = log ((2 : ℝ) ^ 16) := by rw [Real.log_pow]; norm_num
      _ ≤ log p := Real.log_le_log (by positivity) hp'
  have h2 := Real.log_two_gt_d9
  have hd_one_one : (11 : ℝ) ≤ log p := by linarith
  nlinarith

private lemma weierstrass_curve_height_bound_valuation_height_bounds_5_4 (hN : diophantine_approximation_and_torsion.height_bound_property_at_eighty) {F : Type} [Field F]
    [NumberField F] (W : WeierstrassCurve F) {p : ℕ} (hΔ : W.Δ ≠ 0) (hp : p.Prime)
    (pow_k_eq_16 : 2 ^ 16 ≤ p) (h_det_norm_lower_bound : ¬ galois_equivariant_torsion_embedding W p) :
    j_point_height (j_invariant_variant W) ≤ 2 / (p + 1) * ht (j_invariant_variant W) + log p ^ 2 := by
  have h3 : 3 ≤ p := le_trans (by norm_num) pow_k_eq_16
  have h := hN F W p hΔ hp h3 h_det_norm_lower_bound
  have h80 := log_squared_lower_bound_80 pow_k_eq_16
  simp only [diophantine_approximation_and_torsion.constant_eighty, Nat.cast_ofNat] at h
  linarith

theorem main_theorem_9 : height_bound_implication_via_property_c := by
  intro hN F _ _ W p hΔ hp h_log_height_bound_2 _ h_det_norm_lower_bound
  have pow_k_eq_16 : 2 ^ 16 ≤ p := by
    rw [security_parameter_equals_iterated_power_160] at h_log_height_bound_2
    exact le_trans (iterated_power_of_two_lower_bound_16 (by norm_num)) h_log_height_bound_2
  exact weierstrass_curve_height_bound_valuation_height_bounds_5_4 hN W hΔ hp pow_k_eq_16 h_det_norm_lower_bound

theorem opaque_theorem_b : reduction_height_bound_implication_via_property_c := by
  intro hN F _ _ W p hΔ hp h_log_height_bound_2 _ h_det_norm_lower_bound
  have pow_k_eq_16 : 2 ^ 16 ≤ p := by
    rw [tower_exponent_bound_equals_iterated_power] at h_log_height_bound_2
    exact le_trans (iterated_power_of_two_lower_bound_16 (by norm_num)) h_log_height_bound_2
  exact weierstrass_curve_height_bound_valuation_height_bounds_5_4 hN W hΔ hp pow_k_eq_16 h_det_norm_lower_bound

end valuation_height_bounds_4
