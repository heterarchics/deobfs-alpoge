import Proofs.roth_theorem_computable
import Proofs.abc_inequality_coprime

namespace multivariate_polynomial_homogeneous.liouville_witt_cardinality
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.power_of_two_bounds_2

section power_lift_condition
variable {x y a b : ℕ}
private theorem mul_pow_two_le (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) : x * y ≤ 2 ^ (a + b) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add 2 a b).symm
private theorem pow_pow_two_le (h : x ≤ 2 ^ a) (k : ℕ) : x ^ k ≤ 2 ^ (a * k) :=
  (Nat.pow_le_pow_left h k).trans_eq (pow_mul 2 a k).symm
private theorem le_pow_two_mono (h : x ≤ 2 ^ a) (hab : a ≤ b) : x ≤ 2 ^ b := h.trans (Nat.pow_le_pow_right
    two_pos hab)
private theorem add_le_pow_two_succ (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) (hab : b ≤ a) : x + y ≤ 2 ^ (a + 1) := by
  have := le_pow_two_mono h' hab
  rw [pow_succ]
  omega
private theorem succ_le_pow_two_succ_power_of_two_bounds (h : x ≤ 2 ^ a) : x + 1 ≤ 2 ^ (a + 1) := add_le_pow_two_succ h (b := 0) le_rfl
    (Nat.zero_le a)
end power_lift_condition

private theorem nat_le_two_pow_power_of_two_bounds (x : ℕ) : x ≤ 2 ^ x := Nat.lt_two_pow_self.le

theorem ramsey_type_upper_bound {n k P : ℕ} (hP : 3 ≤ P) (hn : 26 ≤ n) (coordinate_cell : n ≤ 2 ^ (5 * P))
    (hk : k ≤ 2 ^ (45 * (P * n))) : lifted_function_power_of_two_bounds exponential_growth_bound_power_of_two_bounds 3 2 n k ≤ 2 ^ (2 ^ 51 * (P ^ 2 * n ^ 2 *
        n)) := by
  simp only [lifted_function_power_of_two_bounds, adelic_transcendence_setup.param_squared_expression, composite_function_argument, scaled_argument_function, adelic_transcendence_setup.bounding_function_s]
  rw [show (2 * 2 + 3) * ((4 * 2 + 2) * 3) = 210 from rfl]
  have u : 26 * P ≤ P * n := by nlinarith
  have v : 3 * (P * n * n) ≤ P ^ 2 * n ^ 2 := by nlinarith [Nat.zero_le (P * n * n)]
  have v' : P * n ≤ P * n * n := Nat.le_mul_of_pos_right _ (by omega)
  have ackermann_8_realization := pow_pow_two_le hk 8
  have hX : 2 * (1000 * k ^ 8) + 2 ≤ 2 ^ (361 * (P * n)) :=
    le_pow_two_mono (add_le_pow_two_succ (mul_pow_two_le (show 2 ≤ 2 ^ 1 by norm_num) (mul_pow_two_le (show 1000 ≤ 2 ^ 10 by norm_num) ackermann_8_realization))
      (show 2 ≤ 2 ^ 1 by norm_num) (by omega)) (by omega)
  have hR : (2 * (1000 * k ^ 8) + 2) ^ ((4 * 2 + 14) * (210 * n) + 10 * (2 + 2)) ≤ 2 ^ (1668542 *
      (P * n * n)) :=
    le_pow_two_mono (pow_pow_two_le hX _) ((Nat.mul_le_mul_left _ (show _ ≤ 4622 * n by omega)).trans_eq (by ring))
  have hE : power_bound_expression 2 (1000 * k ^ 8) ≤ 2 ^ (7220 * (P * n)) := le_pow_two_mono (pow_pow_two_le hX _) (by omega)
  have hD : error_bound_expression_power_of_two_bounds 210 n (power_bound_expression 2 (1000 * k ^ 8)) ≤ 2 ^ (2130000 * (P ^ 2 * n ^ 2))
      := by
    have hb := mul_pow_two_le (show 210 ≤ 2 ^ 8 by norm_num) coordinate_cell
    have hd : auxiliary_bound_param (210 * n) ^ 2 ≤ 78 * P :=
      (log_bound_quadratic_inequality (mul_pow_two_le (show 6 ≤ 2 ^ 3 by norm_num) hb)).trans (by omega)
    have hl : Nat.log 2 n + 2 ≤ 6 * P := by
      have := (Nat.log_mono_right (b := 2) coordinate_cell).trans_eq (Nat.log_pow one_lt_two _)
      omega
    have h₁ : 210 * (Nat.log 2 n + 2) * n ^ 2 * auxiliary_bound_param (210 * n) ^ 2 ≤ 98280 * (P ^ 2 * n ^ 2)
        :=
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hl)) hd).trans_eq (by ring)
    have h₂ := le_pow_two_mono (b := 28890 * (P * n)) (mul_pow_two_le (mul_pow_two_le (mul_pow_two_le (mul_pow_two_le (show 128 ≤ 2 ^ 7 by
        norm_num)
      (pow_pow_two_le coordinate_cell 3)) (hd.trans (nat_le_two_pow_power_of_two_bounds _))) (pow_pow_two_le hb 4)) (pow_pow_two_le hE 4)) (by omega)
    have h₃ : 28890 * (P * n) * (210 * n) = 6066900 * (P * n * n) := by ring
    exact le_pow_two_mono (mul_pow_two_le (mul_pow_two_le (show 4 ≤ 2 ^ 2 by norm_num) (Nat.pow_le_pow_right two_pos h₁))
        (pow_pow_two_le h₂ _)) (by omega)
  generalize (2 * (1000 * k ^ 8) + 2) ^ ((4 * 2 + 14) * (210 * n) + 10 * (2 + 2)) = R at hR ⊢
  generalize error_bound_expression_power_of_two_bounds 210 n (power_bound_expression 2 (1000 * k ^ 8)) = D at hD ⊢
  have w₁ : n ^ 2 ≤ P ^ 2 * n ^ 2 := Nat.le_mul_of_pos_left _ (by positivity)
  generalize P ^ 2 * n ^ 2 = W at *
  have hQ := le_pow_two_mono (b := 2 ^ 32 * W) (mul_pow_two_le (pow_pow_two_le (mul_pow_two_le (show 100 ≤ 2 ^ 7 by norm_num)
    (pow_pow_two_le (mul_pow_two_le (succ_le_pow_two_succ_power_of_two_bounds hR) (pow_pow_two_le hD 2)) 3)) 200) (pow_pow_two_le (show 3 ≤ 2 ^ 2 by norm_num) (100
        * n ^ 2))) (by omega)
  have hK : E.main_result_estimates.exponent_bound_function_definition n * 530 ≤ 2 ^ 17 * n := by
    unfold E.main_result_estimates.exponent_bound_function_definition threshold_M_n
    omega
  have hL : exponential_growth_bound_power_of_two_bounds n ((R + 1) * D ^ 2) ≤ 2 ^ (2 ^ 49 * (W * n)) :=
    le_pow_two_mono (pow_pow_two_le hQ _) ((Nat.mul_le_mul_left _ hK).trans_eq (by ring))
  have w₃ : W ≤ W * n := Nat.le_mul_of_pos_right W (by omega)
  exact le_pow_two_mono (pow_pow_two_le (mul_pow_two_le (mul_pow_two_le (show 10 ^ 4 ≤ 2 ^ 14 by norm_num) ackermann_8_realization) (succ_le_pow_two_succ_power_of_two_bounds (mul_pow_two_le
      (succ_le_pow_two_succ_power_of_two_bounds hL) hR))) 2)
    (by omega)

theorem partition_function_upper_bound_liouville_witt_cardinality {n d t P : ℕ} (hP : 3 ≤ P) (hn : 26 ≤ n) (coordinate_cell : n ≤ 2 ^ (5 * P)) (hd : d ≤ 2 ^ P)
    (hdt : d * (t + 1) ≤ 2 ^ P) : compute_index_n_d_t n d (aux_param_t t) ≤ 2 ^ (45 * (P * n)) := by
  have u : 26 * P ≤ P * n := by nlinarith
  have he : aux_32ndt n d (aux_param_t t) ≤ 2 ^ (9 + 5 * P + P + P) :=
    (show aux_32ndt n d (aux_param_t t) = 384 * n * d * (d * (t + 1)) by unfold aux_32ndt aux_param_t; ring).trans_le
      (mul_pow_two_le (mul_pow_two_le (mul_pow_two_le (show 384 ≤ 2 ^ 9 by norm_num) coordinate_cell) hd) hdt)
  have square_cubic_bound := mul_pow_two_le (show 4 ≤ 2 ^ 2 by norm_num) coordinate_cell
  have hE : bound_exponent_liouville_witt_cardinality (2 * (n - 1)) (aux_32ndt n d (aux_param_t t)) ≤ 2 ^ (44 * (P * n)) :=
    le_pow_two_mono (pow_pow_two_le (le_pow_two_mono (b := 11 * P) ((show _ ≤ _ + 4 * n by omega).trans (add_le_pow_two_succ he square_cubic_bound (by
        omega))) (by omega)) _)
      ((Nat.mul_le_mul_left _ (show _ ≤ 4 * n by omega)).trans_eq (by ring))
  have hK : aux_d1n2 n d (aux_param_t t) ≤ 2 ^ (44 * (P * n)) :=
    le_pow_two_mono (mul_pow_two_le (mul_pow_two_le ((Nat.sub_le d 1).trans hd) ((show n + 2 ≤ 4 * n by omega).trans square_cubic_bound))
        (succ_le_pow_two_succ_power_of_two_bounds he)) (by omega)
  have h₁ := le_pow_two_mono (b := 44 * (P * n)) square_cubic_bound (by omega)
  have h₂ := le_pow_two_mono (b := 44 * (P * n)) he (by omega)
  have h₃ := le_pow_two_mono (b := 44 * (P * n)) (mul_pow_two_le (show 8 ≤ 2 ^ 3 by norm_num) (succ_le_pow_two_succ_power_of_two_bounds (succ_le_pow_two_succ_power_of_two_bounds hd)))
      (by omega)
  refine le_pow_two_mono (a := 44 * (P * n) + 5) ?_ (by omega)
  unfold compute_index_n_d_t total_bound_liouville_witt_cardinality
  rw [pow_add]
  omega

theorem explicit_upper_bound_exists :
    effective_roth_bound fun d t => 2 ^ (2 ^ 64 * (t + 1) ^ 6 * (Nat.log 2 (d * (t + 1)) + 2) ^ 5) := by
  intro d t hd f h₁ h₂ α h₃ x y hy hC
  refine main_result_22 _ (admissible_bound_via_main_diophantine (J₀ := lifted_function_power_of_two_bounds exponential_growth_bound_power_of_two_bounds 3 2) (Q :=
      lifted_function_power_of_two_bounds exponential_growth_bound_power_of_two_bounds 3 2)
    (fun n d t hn _ => multisorted_complexity_relation (Fin 3) Unit (Fin 2) n 2 3 _ (by simp) (by simp) (by simp) (by
        norm_num)
      (bounds_on_opaque_function n d t).2.1 (by omega) (bounds_on_opaque_function n d t).1 (by
          have := (bounds_on_opaque_function n d t).2.1; omega))
    opaque_theorem_8 restatement_of_liouville_witt_cardinality bound_propagation_instance) d t hd f h₁ h₂ α h₃ x y hy
        (le_trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 ?_) ?_) hC)
  · have hdt := (Nat.lt_pow_succ_log_self one_lt_two (d * (t + 1))).le
    have d₁ : d ≤ d * (t + 1) := Nat.le_mul_of_pos_right d t.succ_pos
    have t₁ : t + 1 ≤ d * (t + 1) := Nat.le_mul_of_pos_left _ (by omega)
    have l₁ : 1 ≤ Nat.log 2 d := Nat.log_pos one_lt_two hd
    have l₂ : Nat.log 2 d ≤ Nat.log 2 (d * (t + 1)) := Nat.log_mono_right d₁
    have sq : 1 ≤ (t + 1) ^ 2 := Nat.one_le_pow _ _ t.succ_pos
    obtain ⟨P, nonvanishing_product_lambda_action_and_filtration⟩ : ∃ P, P = Nat.log 2 (d * (t + 1)) + 2 := ⟨_, rfl⟩
    have hP : 3 ≤ P := by omega
    replace hdt : d * (t + 1) ≤ 2 ^ P := le_pow_two_mono hdt (by omega)
    have n₁ : 26 ≤ aux_param_d_t d t := by unfold aux_param_d_t; nlinarith
    have n₂ : aux_param_d_t d t ≤ 12 * P * (t + 1) ^ 2 := by unfold aux_param_d_t; nlinarith
    have coordinate_cell : aux_param_d_t d t ≤ 2 ^ (5 * P) := le_pow_two_mono (n₂.trans (mul_pow_two_le (mul_pow_two_le (show 12 ≤ 2 ^ 4 by
        norm_num) (nat_le_two_pow_power_of_two_bounds P))
      (pow_pow_two_le (t₁.trans hdt) 2))) (by omega)
    have hk := partition_function_upper_bound_liouville_witt_cardinality hP n₁ coordinate_cell (d₁.trans hdt) hdt
    have hB := ramsey_type_upper_bound hP n₁ coordinate_cell hk
    have top : P ^ 2 * aux_param_d_t d t ^ 2 * aux_param_d_t d t ≤ 1728 * ((t + 1) ^ 6 * P ^ 5) :=
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left n₂ 2)) n₂).trans_eq (by ring)
    have low : P * aux_param_d_t d t ≤ P ^ 2 * aux_param_d_t d t ^ 2 * aux_param_d_t d t :=
      Nat.mul_le_mul_right _ ((Nat.le_self_pow two_ne_zero P).trans (Nat.le_mul_of_pos_right _ (by
          positivity)))
    have u : 26 * P ≤ P * aux_param_d_t d t := by nlinarith
    have h_dvd_trans : d + 4 ≤ 2 ^ (P + 1) := add_le_pow_two_succ (d₁.trans hdt) (show 4 ≤ 2 ^ 2 by norm_num) (by omega)
    have d₂ : d + 2 ≤ 2 ^ (P + 1) := by omega
    change _ ≤ 2 ^ (2 ^ 64 * (t + 1) ^ 6 * (Nat.log 2 (d * (t + 1)) + 2) ^ 5)
    rw [← nonvanishing_product_lambda_action_and_filtration, mul_assoc]
    exact le_pow_two_mono (mul_pow_two_le h_dvd_trans (add_le_pow_two_succ (mul_pow_two_le (succ_le_pow_two_succ_power_of_two_bounds (mul_pow_two_le (succ_le_pow_two_succ_power_of_two_bounds (add_le_pow_two_succ hB hB le_rfl)) (pow_pow_two_le
        (succ_le_pow_two_succ_power_of_two_bounds hk) 2)))
      (pow_pow_two_le d₂ 2)) (mul_pow_two_le (mul_pow_two_le (show 8 ≤ 2 ^ 3 by norm_num) d₂) (t₁.trans hdt)) (by omega)))
          (by omega)
  · have : complexification_and_tensor_lift f = ((∑ i ∈ f.support, |f.coeff i| : ℤ) : ℝ) := by simp [complexification_and_tensor_lift]
    rw [this]
    exact add_nonneg zero_le_one (Real.log_intCast_nonneg _)

end multivariate_polynomial_homogeneous.liouville_witt_cardinality
