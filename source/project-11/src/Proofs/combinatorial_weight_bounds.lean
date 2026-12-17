import Proofs.geometric_weight_estimates

namespace multivariate_polynomial_homogeneous.combinatorial_weight_encoding
open bounded_height_framework bounded_height_framework.hilbert_nullstellensatz_core tower_double_exp_bound
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

theorem formula_recursive_bound_estimates (k s : ℕ) (hk : 1 ≤ k) :
    base_weight k s = 1 / ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
  have transition_matrix_existence : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hr : inv_twelve_k_sq k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by unfold inv_twelve_k_sq; field_simp
  unfold base_weight geometric_term k_sq_plus_k_recursive_bound_estimates
  rw [if_neg one_ne_zero, hr, div_pow, one_pow]
  unfold inv_twelve_k_sq
  push_cast
  field_simp
  ring

theorem denominator_lower_bound_combinatorial_weight_encoding (k s : ℕ) (hk : 1 ≤ k) : 2 ≤
    960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) := by
  have h1 : 1 ≤ k ^ 4 := Nat.one_le_pow _ _ hk
  have h2 : 2 ≤ k ^ 2 + k := by nlinarith
  have h3 : 1 ≤ (12 * k ^ 4) ^ (s - 1) := Nat.one_le_pow _ _ (by omega)
  calc 2 ≤ 960 * 1 * 2 * 1 := by norm_num
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) h2) h3

theorem closed_form_combinatorial_weight_encoding_3 (k s : ℕ) (hk : 1 ≤ k) :
    ceiling_ratio_k_over_c k s = k * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) := by
  unfold ceiling_ratio_k_over_c
  rw [formula_recursive_bound_estimates k s hk, one_div, div_inv_eq_mul, ← Nat.cast_mul, Nat.ceil_natCast]

theorem positive_combinatorial_weight_encoding_2 (k s : ℕ) (hk : 1 ≤ k) : 0 < base_weight k s := by
  have hX2 := denominator_lower_bound_combinatorial_weight_encoding k s hk
  have h_pos_x : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1))
  rw [formula_recursive_bound_estimates k s hk]
  exact one_div_pos.mpr h_pos_x

section powers
variable {a k s : ℕ}

theorem polynomial_inequality_k4 (k : ℕ) : 16 * k ^ 4 + 16 * k ^ 3 + 16 ≤ (2 * k + 2) ^ 4 := by
  have : (2 * k + 2) ^ 4 = 16 * k ^ 4 + 16 * k ^ 3 + 16 + (48 * k ^ 3 + 96 * k ^ 2 + 64 * k) :=
      by ring
  omega

theorem poly_exp_bound_inequality (hk : 1 ≤ k) (hs : s ≤ a) :
    960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) ≤ (2 * k + 2) ^ (4 * a + 11) := by
  have q := polynomial_inequality_k4 k
  have h₁ : 960 ≤ (2 * k + 2) ^ 5 := le_trans
      (by norm_num) (Nat.pow_le_pow_left (show 4 ≤ 2 * k + 2 by omega) 5)
  have h₂ : k ^ 2 + k ≤ (2 * k + 2) ^ 2 := by nlinarith
  have h₃ : (12 * k ^ 4) ^ (s - 1) ≤ ((2 * k + 2) ^ 4) ^ a :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by positivity) (by omega))
  calc _ ≤ (2 * k + 2) ^ 5 * (2 * k + 2) ^ 4 * (2 * k + 2) ^ 2 * ((2 * k + 2) ^ 4) ^ a :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₁ (by omega)) h₂) h₃
    _ = _ := by rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, add_comm _ (4 * a)]

theorem real_power_bound (hk : 1 ≤ k) (hs : s ≤ a) : exponential_growth_bound_recursive_bound_estimates k s s ≤ ((2 * k + 2 : ℕ) : ℝ) ^ (4 * (a + 1) +
    (4 * a + 11)) := by
  have h_k_le_d : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he : (k : ℝ) ^ 2 / (3 * inv_twelve_k_sq k) = 4 * (k : ℝ) ^ 4 := by
    unfold inv_twelve_k_sq; field_simp; ring
  have hc : geometric_term k s 1 * inv_twelve_k_sq k = 20 * (k : ℝ) ^ 2 * base_weight k s := by
    unfold base_weight; field_simp
  have q := polynomial_inequality_k4 k
  have hN : (4 * k ^ 4 + 2) ^ (s + 1) * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤
      (2 * k + 2) ^ (4 * (a + 1) + (4 * a + 11)) := by
    rw [pow_add (2 * k + 2) (4 * (a + 1)), pow_mul]
    exact Nat.mul_le_mul
      ((Nat.pow_le_pow_left
          (by omega) _).trans (Nat.pow_le_pow_right
          (by positivity) (by omega))) (poly_exp_bound_inequality hk hs)
  unfold exponential_growth_bound_recursive_bound_estimates
  rw [he, hc, formula_recursive_bound_estimates k s hk, mul_one_div, div_div_eq_mul_div]
  refine (div_le_self (by positivity) (by nlinarith)).trans ?_
  exact_mod_cast hN
end powers

end multivariate_polynomial_homogeneous.combinatorial_weight_encoding
