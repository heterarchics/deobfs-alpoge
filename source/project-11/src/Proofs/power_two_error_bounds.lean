import Proofs.error_bound_lifted

namespace bounded_height_framework.power_of_two_bounds_2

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

theorem log_bound_quadratic_inequality {b x : ℕ} (h : 6 * b ≤ 2 ^ x) : auxiliary_bound_param b ^ 2 ≤ 8 * x + 26 := by
  have h₁ : Nat.log 2 (6 * b) ≤ x := (Nat.log_mono_right h).trans_eq (Nat.log_pow one_lt_two x)
  have h₂ := Nat.sqrt_le' (Nat.log 2 (6 * b) + 1)
  unfold auxiliary_bound_param
  generalize Nat.sqrt (Nat.log 2 (6 * b) + 1) = r at h₂
  have h₃ : (2 * r + 3) ^ 2 ≤ 8 * r ^ 2 + 18 := by
    zify
    nlinarith [sq_nonneg (2 * (r : ℤ) - 3)]
  omega

theorem lower_bound_error_expression {c n E : ℕ} (hc : 0 < c) (hn : 0 < n) (hE : 0 < E) :
    2 ^ n ^ 2 ≤ error_bound_expression_power_of_two_bounds c n E := by
  have pos : 0 < auxiliary_bound_param (c * n) := Nat.succ_pos _
  have h : n ^ 2 ≤ c * (Nat.log 2 n + 2) * n ^ 2 * auxiliary_bound_param (c * n) ^ 2 :=
    (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_mul_of_pos_right _ (by positivity))
  exact ((Nat.pow_le_pow_right two_pos h).trans (Nat.le_mul_of_pos_left _ four_pos)).trans
    (Nat.le_mul_of_pos_right _ (by positivity))

theorem upper_bound_error_expression {c n E j : ℕ} (hj : 2 ≤ j) (hc : c ≤ 2 ^ 17 * j) (hn : 65 ≤ n) (hn' : n < 2 ^ (4 * j - 1))
    (hE : E ≤ 2 ^ (7700 * (j * n))) :
    error_bound_expression_power_of_two_bounds c n E ≤ 2 ^ (2 ^ 17 * ((160 * j + 31517) * (j * n * (j * n)))) := by
  have h_mul_le_2 : j * 65 ≤ j * n := Nat.mul_le_mul_left j hn
  have hb : c * n ≤ 2 ^ (17 + j + (4 * j - 1)) :=
    mul_pow_two_le (hc.trans (mul_pow_two_le (le_refl (2 ^ 17)) Nat.lt_two_pow_self.le)) hn'.le
  have hd : auxiliary_bound_param (c * n) ^ 2 ≤ 40 * j + 178 :=
    (log_bound_quadratic_inequality (mul_pow_two_le (show 6 ≤ 2 ^ 3 by norm_num) hb)).trans (by omega)
  have hl : Nat.log 2 n + 2 ≤ 4 * j := by
    have := Nat.log_lt_of_lt_pow (by omega) hn'
    omega
  have h₁ : c * (Nat.log 2 n + 2) * n ^ 2 * auxiliary_bound_param (c * n) ^ 2 ≤ 2 ^ 17 * ((160 * j + 712) * (j * n * (j * n))) :=
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul hc hl)) hd).trans_eq (by ring)
  have h₂ : 128 * n ^ 3 * auxiliary_bound_param (c * n) ^ 2 * (c * n) ^ 4 * E ^ 4 ≤ 2 ^ (30804 * (j * n)) :=
    le_pow_two_mono (mul_pow_two_le (mul_pow_two_le (mul_pow_two_le (mul_pow_two_le (show 128 ≤ 2 ^ 7 by norm_num) (pow_pow_two_le hn'.le 3))
      (hd.trans Nat.lt_two_pow_self.le)) (pow_pow_two_le hb 4)) (pow_pow_two_le hE 4)) (by omega)
  have h₃ : 30804 * (j * n) * (c * n) ≤ 2 ^ 17 * (30804 * (j * n * (j * n))) :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right n hc)).trans_eq (by ring)
  have h₄ : 0 < j * n * (j * n) := by positivity
  refine le_pow_two_mono (mul_pow_two_le (mul_pow_two_le (show 4 ≤ 2 ^ 2 by norm_num) (Nat.pow_le_pow_right two_pos h₁)) (pow_pow_two_le h₂ _)) ?_
  have e : (160 * j + 31517) * (j * n * (j * n)) = (160 * j + 712) * (j * n * (j * n)) + 30805 * (j * n * (j * n)) := by
    ring
  omega

theorem depth_bound_estimate_holds : depth_bound_estimate := by
  intro hS L K j hj hK hL
  have hk := hS j hj
  have hn : 65 ≤ adelic_transcendence_setup.depth j + 1 := Nat.succ_le_succ ((show 64 = 2 ^ 6 from rfl).trans_le
    (Nat.pow_le_pow_right two_pos (show 6 ≤ adelic_transcendence_setup.linear_index j by unfold adelic_transcendence_setup.linear_index; omega)))
  have hn' : adelic_transcendence_setup.depth j + 1 < 2 ^ (4 * j - 1) := by
    have h : 2 ^ (adelic_transcendence_setup.linear_index j + 1) ≤ 2 ^ (4 * j - 1) :=
      Nat.pow_le_pow_right two_pos (by unfold adelic_transcendence_setup.linear_index; omega)
    rw [pow_succ] at h
    unfold adelic_transcendence_setup.depth at hn ⊢
    omega
  simp only [adelic_transcendence_setup.eval_with_offset, lifted_function_power_of_two_bounds, adelic_transcendence_setup.param_squared_expression, composite_function_argument, scaled_argument_function]
  generalize adelic_transcendence_setup.depth j + 1 = n at *
  generalize adelic_transcendence_setup.size j = k at *
  obtain ⟨a, ha, a₁, a₂⟩ : ∃ a, (4 * 2 + 2) * (3 * adelic_transcendence_setup.scaled_j j + 5) = a ∧ 0 < a ∧ a ≤ 18030 * j :=
    ⟨_, rfl, by omega, by unfold adelic_transcendence_setup.scaled_j; omega⟩
  rw [ha]
  rw [mul_assoc] at hk
  have h_mul_le_2 : j * 65 ≤ j * n := Nat.mul_le_mul_left j hn
  have ackermann_8_realization := pow_pow_two_le hk 8
  have hX : 2 * (1000 * k ^ 8) + 2 ≤ 2 ^ (385 * (j * n)) :=
    le_pow_two_mono (add_le_pow_two_succ (mul_pow_two_le (show 2 ≤ 2 ^ 1 by norm_num) (mul_pow_two_le (show 1000 ≤ 2 ^ 10 by norm_num) ackermann_8_realization))
      (show 2 ≤ 2 ^ 1 by norm_num) (by omega)) (by omega)
  have hR : adelic_transcendence_setup.bounding_function_s a 2 n (1000 * k ^ 8) ≤ 2 ^ (1068999085 * (j * n * (j * n))) := by
    have h₁ : (2 * 2 + 3) * a * n ≤ 126210 * (j * n) :=
      (Nat.mul_le_mul_right n (show (2 * 2 + 3) * a ≤ 126210 * j by omega)).trans_eq (mul_assoc _ _ _)
    have h₂ : (4 * 2 + 14) * ((2 * 2 + 3) * a * n) + 10 * (2 + 2) ≤ 2776621 * (j * n) := by omega
    exact le_pow_two_mono (pow_pow_two_le hX _) ((Nat.mul_le_mul_left _ h₂).trans_eq (by ring))
  have hD := upper_bound_error_expression (c := (2 * 2 + 3) * a) (E := power_bound_expression 2 (1000 * k ^ 8)) hj (by omega) hn hn'
    (le_pow_two_mono (pow_pow_two_le hX (4 * 2 + 12)) (by omega))
  have hD' := lower_bound_error_expression (c := (2 * 2 + 3) * a) (n := n) (E := power_bound_expression 2 (1000 * k ^ 8))
    (by omega) (by omega) (Nat.pow_pos (by omega))
  generalize adelic_transcendence_setup.bounding_function_s a 2 n (1000 * k ^ 8) = R at *
  generalize error_bound_expression_power_of_two_bounds ((2 * 2 + 3) * a) n (power_bound_expression 2 (1000 * k ^ 8)) = D at *
  have psi_alpha : j * n ≤ j * n * (j * n) := Nat.le_mul_self _
  have e₁ : 2 ^ 28 * j ^ 2 * (j + 300) * n ^ 2 * K = 2 ^ 28 * ((j * (j * n * (j * n)) + 300 * (j * n * (j * n))) * K) := by
    ring
  rw [show (160 * j + 31517) * (j * n * (j * n)) = 160 * (j * (j * n * (j * n))) + 31517 * (j * n * (j * n)) by ring] at hD
  generalize j * n * (j * n) = U at *
  have hm : (R + 1) * D ^ 2 ≤ 2 ^ (41943040 * (j * U + 300 * U)) := le_pow_two_mono (mul_pow_two_le (succ_le_pow_two_succ_power_of_two_bounds hR) (pow_pow_two_le hD 2)) (by omega)
  have h_support_finite_2 := (hL _ (hD'.trans ((Nat.le_self_pow two_ne_zero D).trans (Nat.le_mul_of_pos_left _ R.succ_pos)))).trans
    (pow_pow_two_le hm K)
  have hW : j * U + 300 * U ≤ (j * U + 300 * U) * K := Nat.le_mul_of_pos_right _ hK
  rw [mul_assoc] at h_support_finite_2
  refine le_pow_two_mono (add_le_pow_two_succ (pow_pow_two_le (mul_pow_two_le (mul_pow_two_le (show 10 ^ 4 ≤ 2 ^ 14 by norm_num) ackermann_8_realization)
    (succ_le_pow_two_succ_power_of_two_bounds (mul_pow_two_le (succ_le_pow_two_succ_power_of_two_bounds h_support_finite_2) hR))) 2) (show 2 ≤ 2 ^ 1 by norm_num) (by omega)) ?_
  rw [e₁]
  omega

end bounded_height_framework.power_of_two_bounds_2
