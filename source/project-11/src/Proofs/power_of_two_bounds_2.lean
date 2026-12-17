import Proofs.approximation_bound_conjecture
import Proofs.power_two_error_bounds
import Proofs.exponent_power_of_two_bound

namespace bounded_height_framework.power_of_two_bounds_2
open E witt_vector_weighted_frobenius

section power_lift_condition
variable {x y a b : ℕ}
private theorem mul_pow_two_le (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) : x * y ≤ 2 ^ (a + b) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add 2 a b).symm
private theorem pow_pow_two_le (h : x ≤ 2 ^ a) (k : ℕ) : x ^ k ≤ 2 ^ (a * k) :=
  (Nat.pow_le_pow_left h k).trans_eq (pow_mul 2 a k).symm
private theorem le_pow_two_mono (h : x ≤ 2 ^ a) (hab : a ≤ b) : x ≤ 2 ^ b := h.trans (Nat.pow_le_pow_right two_pos hab)
private theorem add_le_pow_two_succ (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) (hab : b ≤ a) : x + y ≤ 2 ^ (a + 1) := by
  have := le_pow_two_mono h' hab
  rw [pow_succ]
  omega
private theorem succ_le_pow_two_succ_power_of_two_bounds (h : x ≤ 2 ^ a) : x + 1 ≤ 2 ^ (a + 1) := add_le_pow_two_succ h (b := 0) le_rfl (Nat.zero_le a)
end power_lift_condition

private theorem nat_le_two_pow_power_of_two_bounds (x : ℕ) : x ≤ 2 ^ x := Nat.lt_two_pow_self.le

theorem witt_vector_count_upper {k x : ℕ} (hx : 1 ≤ x) (hk : k ≤ 2 ^ x) : multivariate_polynomial_homogeneous.number_field_height_witt.combined_degree_bound_number_field_height_witt k ≤ 2 ^ (9 * x + 23) := by
  have degree_formula_local_embedding_approximation : k + 2 ≤ 2 ^ (x + 1) := add_le_pow_two_succ hk (show 2 ≤ 2 ^ 1 by norm_num) hx
  have ceiling_quotient_formula : k + 1 ≤ 2 ^ (x + 1) := succ_le_pow_two_succ_power_of_two_bounds hk
  have c : 16 ≤ 2 ^ 4 := by norm_num
  exact le_pow_two_mono (mul_pow_two_le (mul_pow_two_le (show 32 ≤ 2 ^ 5 by norm_num) (pow_pow_two_le ceiling_quotient_formula 2)) (add_le_pow_two_succ (add_le_pow_two_succ
    (mul_pow_two_le (mul_pow_two_le (show 128 ≤ 2 ^ 7 by norm_num) (pow_pow_two_le degree_formula_local_embedding_approximation 2)) (pow_pow_two_le degree_formula_local_embedding_approximation 5)) (mul_pow_two_le c (pow_pow_two_le degree_formula_local_embedding_approximation 5)) (by omega))
    (mul_pow_two_le c (pow_pow_two_le ceiling_quotient_formula 3)) (by omega))) (by omega)

theorem opaque_fn_double_inequality {l : ℕ} (hl : 16 ≤ l) : 4 * l ≤ half_power_of_two l ∧ 4 * (half_power_of_two l + 1) ≤ 2 ^ l := by
  obtain ⟨j, rfl⟩ : ∃ j, l = j + 8 := ⟨l - 8, by omega⟩
  have h := nat_le_two_pow_power_of_two_bounds j
  rw [half_power_of_two, show j + 8 - 3 = j + 5 from rfl, pow_add, pow_add]
  omega

theorem opaque_fn_exp_bound {l : ℕ} (hl : 16 ≤ l) : witt_vector_dimension l ≤ 2 ^ (10 * (l * (half_power_of_two l + 1))) := by
  obtain ⟨h₁, h₂⟩ := opaque_fn_double_inequality hl
  have hN : composite_bound_b l ≤ 2 ^ (1 + l + l * 2) :=
    mul_pow_two_le (show 16 * l + 34 ≤ 2 ^ (1 + l) by rw [pow_add]; omega) (pow_pow_two_le (show half_power_of_two l + 1 ≤ 2 ^ l by omega) 2)
  unfold witt_vector_dimension weighted_degree_support.bound_r_m_N
  generalize half_power_of_two l = m at *
  refine le_pow_two_mono (mul_pow_two_le (mul_pow_two_le (mul_pow_two_le (show 2 * (m + 1) + 2 ≤ 2 ^ l by omega) hN)
    ((Nat.factorial_le_pow _).trans (pow_pow_two_le (show 2 * m ≤ 2 ^ l by omega) _))) (pow_pow_two_le (succ_le_pow_two_succ_power_of_two_bounds hN) _)) ?_
  have : 2 * m ≤ l * m := Nat.mul_le_mul_right m (by omega)
  nlinarith

theorem support_size_decreases {d P : ℕ} (hP : 2 ≤ P) (hd : d + 1 ≤ P) :
    multivariate_polynomial_homogeneous.number_field_height_witt.combined_degree_bound_number_field_height_witt (height_bound_monomial_system.threshold_k d (88 * P) 4 (800 * P) (half_power_of_two (800 * P)) (witt_vector_dimension (800 * P))) ≤
      2 ^ (2 ^ 17 * (P * (half_power_of_two (800 * P) + 1))) := by
  obtain ⟨h₁, h₂⟩ := opaque_fn_double_inequality (show 16 ≤ 800 * P by omega)
  have hκ := opaque_fn_exp_bound (show 16 ≤ 800 * P by omega)
  rw [mul_assoc 800] at hκ
  unfold height_bound_monomial_system.threshold_k height_bound_monomial_system.spectral_decomposition_core height_bound_monomial_system.exists_renaming_subgroup
  generalize witt_vector_dimension (800 * P) = κ at *
  generalize half_power_of_two (800 * P) = m at *
  have u : P * 6401 ≤ P * (m + 1) := Nat.mul_le_mul_left P (by omega)
  have h₃ : (3 + d) * (d + 1) ≤ P * (m + 1) := (mul_comm _ _).trans_le (Nat.mul_le_mul hd (by omega))
  have hT := mul_pow_two_le (mul_pow_two_le (show 8 ≤ 2 ^ 3 by norm_num) (pow_pow_two_le (show m + 1 ≤ 2 ^ (800 * P) by omega) 2))
    (nat_le_two_pow_power_of_two_bounds (800 * P + 4 + 1))
  have hG := mul_pow_two_le (le_pow_two_mono (pow_pow_two_le (mul_pow_two_le (show 8 ≤ 2 ^ 3 by norm_num) (nat_le_two_pow_power_of_two_bounds d)) (d + 1)) h₃) (succ_le_pow_two_succ_power_of_two_bounds hκ)
  have hk := mul_pow_two_le (mul_pow_two_le (mul_pow_two_le (show 100 ≤ 2 ^ 7 by norm_num) (nat_le_two_pow_power_of_two_bounds d)) (pow_pow_two_le (nat_le_two_pow_power_of_two_bounds (88 * P)) 4))
    ((add_comm _ _).trans_le (add_le_pow_two_succ hG hT (by omega)))
  exact le_pow_two_mono (witt_vector_count_upper (by omega) hk) (by omega)

theorem main_complexity_bound_power_of_two_bounds {a s n k P : ℕ} (hP : 2 ≤ P) (hs : s ≤ P) (ha : a ≤ 2 ^ 15 * P ^ 3) (hn : 0 < n)
    (hn' : 4 * n ≤ 2 ^ (800 * P)) (hk : k ≤ 2 ^ (2 ^ 17 * (P * n))) :
    lifted_function_power_of_two_bounds exponential_growth_bound_power_of_two_bounds a s n k ≤ 2 ^ (2 ^ 85 * (P ^ 7 * n ^ 2 * n)) := by
  simp only [lifted_function_power_of_two_bounds, adelic_transcendence_setup.param_squared_expression, composite_function_argument, scaled_argument_function, adelic_transcendence_setup.bounding_function_s]
  obtain ⟨c, hc, c₁⟩ : ∃ c, (2 * s + 3) * ((4 * s + 2) * a) = c ∧ c ≤ 2 ^ 20 * P ^ 5 := by
    refine ⟨_, rfl, (Nat.mul_le_mul (show _ ≤ 4 * P by omega) (Nat.mul_le_mul (show _ ≤ 8 * P by omega) ha)).trans_eq ?_⟩
    ring
  rw [hc]
  have coordinate_cell : n ≤ 2 ^ (800 * P) := by omega
  have u : P ≤ P * n := Nat.le_mul_of_pos_right P hn
  have h_gaussian_step : P * n ≤ P * n * P := Nat.le_mul_of_pos_right _ (by omega)
  have ackermann_8_realization := pow_pow_two_le hk 8
  have hX : 2 * (1000 * k ^ 8) + 2 ≤ 2 ^ (2 ^ 21 * (P * n)) :=
    le_pow_two_mono (add_le_pow_two_succ (mul_pow_two_le (show 2 ≤ 2 ^ 1 by norm_num) (mul_pow_two_le (show 1000 ≤ 2 ^ 10 by norm_num) ackermann_8_realization))
      (show 2 ≤ 2 ^ 1 by norm_num) (by omega)) (by omega)
  have hR : (2 * (1000 * k ^ 8) + 2) ^ ((4 * s + 14) * (c * n) + 10 * (s + 2)) ≤ 2 ^ (2 ^ 45 * (P ^ 7 * n ^ 2)) := by
    have h₁ : (4 * s + 14) * (c * n) ≤ 11 * 2 ^ 20 * (P * n * P ^ 5) :=
      (Nat.mul_le_mul (show _ ≤ 11 * P by omega) (Nat.mul_le_mul_right n c₁)).trans_eq (by ring)
    have h₂ : P * n ≤ P * n * P ^ 5 := Nat.le_mul_of_pos_right _ (by positivity)
    have h₃ : (4 * s + 14) * (c * n) + 10 * (s + 2) ≤ 2 ^ 24 * (P * n * P ^ 5) := by omega
    exact le_pow_two_mono (pow_pow_two_le hX _) ((Nat.mul_le_mul_left _ h₃).trans_eq (by ring))
  have hE : power_bound_expression s (1000 * k ^ 8) ≤ 2 ^ (2 ^ 25 * (P * n * P)) :=
    le_pow_two_mono (pow_pow_two_le hX _) ((Nat.mul_le_mul_left _ (show 4 * s + 12 ≤ 16 * P by omega)).trans_eq (by ring))
  have eisenstein_series_bounds_2 : 0 < P ^ 7 * n ^ 2 := by positivity
  have hD : error_bound_expression_power_of_two_bounds c n (power_bound_expression s (1000 * k ^ 8)) ≤ 2 ^ (2 ^ 49 * (P ^ 7 * n ^ 2)) := by
    have hb := mul_pow_two_le (c₁.trans (mul_pow_two_le (le_refl (2 ^ 20)) (pow_pow_two_le (nat_le_two_pow_power_of_two_bounds P) 5))) coordinate_cell
    have hd : auxiliary_bound_param (c * n) ^ 2 ≤ 2 ^ 13 * P :=
      (log_bound_quadratic_inequality (mul_pow_two_le (show 6 ≤ 2 ^ 3 by norm_num) hb)).trans (by omega)
    have hl : Nat.log 2 n + 2 ≤ 2 ^ 10 * P := by
      have := (Nat.log_mono_right (b := 2) coordinate_cell).trans_eq (Nat.log_pow one_lt_two _)
      omega
    have h₁ : c * (Nat.log 2 n + 2) * n ^ 2 * auxiliary_bound_param (c * n) ^ 2 ≤ 2 ^ 43 * (P ^ 7 * n ^ 2) :=
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul c₁ hl)) hd).trans_eq (by ring)
    have h₂ := le_pow_two_mono (b := 2 ^ 28 * (P * n * P)) (mul_pow_two_le (mul_pow_two_le (mul_pow_two_le (mul_pow_two_le (show 128 ≤ 2 ^ 7 by norm_num)
      (pow_pow_two_le coordinate_cell 3)) (hd.trans (nat_le_two_pow_power_of_two_bounds _))) (pow_pow_two_le hb 4)) (pow_pow_two_le hE 4)) (by omega)
    have h₃ : 2 ^ 28 * (P * n * P) * (c * n) ≤ 2 ^ 48 * (P ^ 7 * n ^ 2) :=
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right n c₁)).trans_eq (by ring)
    exact le_pow_two_mono (mul_pow_two_le (mul_pow_two_le (show 4 ≤ 2 ^ 2 by norm_num) (Nat.pow_le_pow_right two_pos h₁)) (pow_pow_two_le h₂ _)) (by omega)
  generalize (2 * (1000 * k ^ 8) + 2) ^ ((4 * s + 14) * (c * n) + 10 * (s + 2)) = R at hR ⊢
  generalize error_bound_expression_power_of_two_bounds c n (power_bound_expression s (1000 * k ^ 8)) = D at hD ⊢
  have w₁ : n ^ 2 ≤ P ^ 7 * n ^ 2 := Nat.le_mul_of_pos_left _ (by positivity)
  have w₂ : P * n ≤ P ^ 7 * n ^ 2 := Nat.mul_le_mul (Nat.le_self_pow (by norm_num) P) (Nat.le_self_pow two_ne_zero n)
  generalize P ^ 7 * n ^ 2 = W at *
  have hQ := le_pow_two_mono (b := 2 ^ 62 * W) (mul_pow_two_le (pow_pow_two_le (mul_pow_two_le (show 100 ≤ 2 ^ 7 by norm_num)
    (pow_pow_two_le (mul_pow_two_le (succ_le_pow_two_succ_power_of_two_bounds hR) (pow_pow_two_le hD 2)) 3)) 200) (pow_pow_two_le (show 3 ≤ 2 ^ 2 by norm_num) (100 * n ^ 2))) (by omega)
  have hL : exponential_growth_bound_power_of_two_bounds n ((R + 1) * D ^ 2) ≤ 2 ^ (2 ^ 83 * (W * n)) :=
    le_pow_two_mono (pow_pow_two_le hQ _) ((Nat.mul_le_mul_left _ (exponent_bound_linear_inequality hn)).trans_eq (by ring))
  have w₃ : W ≤ W * n := Nat.le_mul_of_pos_right W hn
  exact le_pow_two_mono (pow_pow_two_le (mul_pow_two_le (mul_pow_two_le (show 10 ^ 4 ≤ 2 ^ 14 by norm_num) ackermann_8_realization) (succ_le_pow_two_succ_power_of_two_bounds (mul_pow_two_le (succ_le_pow_two_succ_power_of_two_bounds hL) hR))) 2)
    (by omega)

theorem uniform_bound_conjecture_implies_opaque_proposition : uniform_bound_conjecture := by
  intro d t
  obtain ⟨P, nonvanishing_product_lambda_action_and_filtration⟩ : ∃ P, P = 2 ^ d * (t + 2) := ⟨_, rfl⟩
  have el : height_bound_monomial_system.s_eq_lam 4 d t = 800 * P := by rw [height_bound_monomial_system.s_eq_lam, nonvanishing_product_lambda_action_and_filtration]; ring
  have sc_inv_t_pow_a : height_bound_monomial_system.rank_bound_height_bound_monomial_system d t = 88 * P := by rw [height_bound_monomial_system.rank_bound_height_bound_monomial_system, nonvanishing_product_lambda_action_and_filtration]; ring
  have hd : 2 * (d + 1) ≤ P := nonvanishing_product_lambda_action_and_filtration ▸ (mul_comm _ _).trans_le (Nat.mul_le_mul Nat.lt_two_pow_self (by omega))
  have hk := support_size_decreases (d := d) (P := P) (by omega) (by omega)
  obtain ⟨-, hn⟩ := opaque_fn_double_inequality (show 16 ≤ 800 * P by omega)
  have ha : (17 + 3 * (88 * P) ^ 2) * d ≤ 2 ^ 15 * P ^ 3 := by
    have : 1 ≤ P ^ 2 := Nat.one_le_pow _ _ (by omega)
    exact (Nat.mul_le_mul (show _ ≤ 2 ^ 15 * P ^ 2 by rw [mul_pow]; omega) (show d ≤ P by omega)).trans_eq (by ring)
  have hB := main_complexity_bound_power_of_two_bounds (s := d + 1) (n := half_power_of_two (800 * P) + 1) (by omega) (by omega) ha (Nat.succ_pos _) hn hk
  simp only [cubed_degree_constant, parameter_composition, auxiliary_computation, scaled_quadratic_bound_power_of_two_bounds, auxiliary_nat_computation, height_bound_monomial_system.degree_bound_height_bound_monomial_system, multivariate_polynomial_homogeneous.weil_height_bounds_2.cubic_bound_constant_scaled, multivariate_polynomial_homogeneous.weil_height_bounds_2.cubic_bound_constant, el, sc_inv_t_pow_a]
  rw [mul_assoc 2500, ← nonvanishing_product_lambda_action_and_filtration]
  generalize lifted_function_power_of_two_bounds exponential_growth_bound_power_of_two_bounds _ _ _ _ = B at hB ⊢
  generalize multivariate_polynomial_homogeneous.number_field_height_witt.combined_degree_bound_number_field_height_witt _ = k at hk ⊢
  have n0 : 0 < half_power_of_two (800 * P) + 1 := Nat.succ_pos _
  generalize half_power_of_two (800 * P) + 1 = n at *
  have u : P ≤ P * n := Nat.le_mul_of_pos_right P n0
  have w : P * n ≤ P ^ 7 * n ^ 2 * n :=
    Nat.mul_le_mul_right n ((Nat.le_self_pow (by norm_num) P).trans (Nat.le_mul_of_pos_right _ (by positivity)))
  have coordinate_cell : n ≤ 2 ^ (800 * P) := by omega
  have top : 2 ^ 86 * (P ^ 7 * n ^ 2 * n) ≤ 2 ^ (2500 * P) :=
    le_pow_two_mono (mul_pow_two_le (le_refl (2 ^ 86)) (mul_pow_two_le (mul_pow_two_le (pow_pow_two_le (nat_le_two_pow_power_of_two_bounds P) 7) (pow_pow_two_le coordinate_cell 2)) coordinate_cell)) (by omega)
  generalize P ^ 7 * n ^ 2 * n = V at *
  have c : 100 ≤ 2 ^ 7 := by norm_num
  have hC := mul_pow_two_le (nat_le_two_pow_power_of_two_bounds (88 * P)) (mul_pow_two_le c ((add_comm _ _).trans_le (add_le_pow_two_succ
    (mul_pow_two_le (nat_le_two_pow_power_of_two_bounds (d + 1)) (pow_pow_two_le (nat_le_two_pow_power_of_two_bounds (88 * P)) 4)) (mul_pow_two_le c (pow_pow_two_le (nat_le_two_pow_power_of_two_bounds (d + 1)) 3)) (by omega))))
  have h₁ := (add_comm _ _).trans_le (add_le_pow_two_succ hB hC (by omega))
  have h₂ := (add_comm _ _).trans_le (add_le_pow_two_succ (mul_pow_two_le (succ_le_pow_two_succ_power_of_two_bounds hB) hk) h₁ (by omega))
  exact le_pow_two_mono (succ_le_pow_two_succ_power_of_two_bounds h₂) (le_trans (by omega) top)

end bounded_height_framework.power_of_two_bounds_2
