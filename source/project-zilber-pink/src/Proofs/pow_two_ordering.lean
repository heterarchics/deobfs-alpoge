module
public import Proofs.function_encoding_boundedness

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.cone_bound_implication_chain

def p_adic_field_data (x n : ℕ) : Prop := x ≤ 2 ^ n
def covering_condition_weight_decomposition_proximity (x n : ℕ) : Prop := 2 ^ n ≤ x
def eq_pow_two (x n : ℕ) : Prop := x = 2 ^ n

variable {x y n m : ℕ}

theorem eq_pow_two.up (h : eq_pow_two x n) : p_adic_field_data x n := by
  exact h.le
theorem eq_pow_two.lo (h : eq_pow_two x n) : covering_condition_weight_decomposition_proximity x n := by
  exact h.ge

theorem integral_lub_minimal (hx : p_adic_field_data x n) (hy : covering_condition_weight_decomposition_proximity y m) (h : n ≤ m) : x ≤ y := by
  exact hx.trans ((Nat.pow_le_pow_right two_pos h).trans hy)
theorem lt_of_lt_x (hx : p_adic_field_data x n) (hy : covering_condition_weight_decomposition_proximity y m) (h : n < m) : x < y := by
  exact hx.trans_lt ((Nat.pow_lt_pow_right one_lt_two h).trans_le hy)
theorem p_adic_field_data.mono (hx : p_adic_field_data x n) (h : n ≤ m) : p_adic_field_data x m := by
  exact hx.trans (Nat.pow_le_pow_right two_pos h)
theorem covering_condition_weight_decomposition_proximity.mono (hx : covering_condition_weight_decomposition_proximity x n) (h : m ≤ n) : covering_condition_weight_decomposition_proximity x m := by
  exact (Nat.pow_le_pow_right two_pos h).trans hx
theorem p_adic_field_data.Le_antitone (hy : p_adic_field_data y n) (h : x ≤ y) : p_adic_field_data x n := by
  exact h.trans hy
theorem covering_condition_weight_decomposition_proximity.Le_antitone (hx : covering_condition_weight_decomposition_proximity x n) (h : x ≤ y) : covering_condition_weight_decomposition_proximity y n := by
  exact hx.trans h

theorem p_adic_field_data.integrable_zero_2 : p_adic_field_data 0 0 := by
  exact Nat.zero_le _
theorem p_adic_field_data.one_2 : p_adic_field_data 1 0 := by
  exact le_rfl
theorem p_adic_field_data.iterate_R_ge_two : p_adic_field_data 2 1 := by
  exact le_rfl
theorem p_adic_field_data.self_2 (n : ℕ) : p_adic_field_data (OfNat.ofNat n) (OfNat.ofNat n) := by
  exact (Nat.lt_two_pow_self).le
theorem p_adic_field_data.is_pow_two_of_pow (n : ℕ) : p_adic_field_data (2 ^ n) n := by
  exact le_rfl
theorem p_adic_field_data.add (hx : p_adic_field_data x n) (hy : p_adic_field_data y m) : p_adic_field_data (x + y) (max n m + 1) := by
  have h1 := hx.mono (le_max_left n m)
  have h2 := hy.mono (le_max_right n m)
  unfold p_adic_field_data at *
  rw [pow_succ]
  omega
theorem p_adic_field_data.mul (hx : p_adic_field_data x n) (hy : p_adic_field_data y m) : p_adic_field_data (x * y) (n + m) := by
  rw [p_adic_field_data, pow_add]
  exact Nat.mul_le_mul hx hy
theorem p_adic_field_data.pow (hx : p_adic_field_data x n) (k : ℕ) : p_adic_field_data (x ^ k) (k * n) := by
  rw [p_adic_field_data, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left hx k
theorem p_adic_field_data.bounded_div_instance (hx : p_adic_field_data x n) (hy : covering_condition_weight_decomposition_proximity y m) : p_adic_field_data (x / y) (n - m) := by
  rcases Nat.eq_zero_or_pos y with rfl | hy0
  · simp [p_adic_field_data]
  refine Nat.div_le_of_le_mul (hx.trans ?_)
  calc 2 ^ n ≤ 2 ^ (m + (n - m)) := Nat.pow_le_pow_right two_pos (by omega)
    _ = 2 ^ m * 2 ^ (n - m) := pow_add _ _ _
    _ ≤ y * 2 ^ (n - m) := Nat.mul_le_mul_right _ hy
theorem p_adic_field_data.log_bound_by_c (hx : p_adic_field_data x n) : Nat.log 2 x ≤ n := by
  calc Nat.log 2 x ≤ Nat.log 2 (2 ^ n) := Nat.log_mono_right hx
    _ = n := Nat.log_pow one_lt_two n
theorem p_adic_field_data.theta_log_map (hx : p_adic_field_data x n) (hn : p_adic_field_data (n + 1) m) : p_adic_field_data (theta_log_map x) (3 * m) := by
  have h : Nat.log 2 x + 1 ≤ 2 ^ m := (Nat.succ_le_succ hx.log_bound_by_c).trans hn
  rw [p_adic_field_data, entropy_decomposition_determinant.circuit_complexity_encoding.theta_log_map, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left h 3

theorem covering_condition_weight_decomposition_proximity.is_pow_two_of_one_le (h : 1 ≤ x) : covering_condition_weight_decomposition_proximity x 0 := by
  exact h
theorem covering_condition_weight_decomposition_proximity.to_nat_primrec (h : covering_condition_weight_decomposition_proximity x n) : 1 ≤ x := by
  exact (Nat.one_le_two_pow).trans h
theorem covering_condition_weight_decomposition_proximity.is_pow_two_of_pow (n : ℕ) : covering_condition_weight_decomposition_proximity (2 ^ n) n := by
  exact le_rfl
theorem covering_condition_weight_decomposition_proximity.mul (hx : covering_condition_weight_decomposition_proximity x n) (hy : covering_condition_weight_decomposition_proximity y m) : covering_condition_weight_decomposition_proximity (x * y) (n + m) := by
  rw [covering_condition_weight_decomposition_proximity, pow_add]
  exact Nat.mul_le_mul hx hy
theorem covering_condition_weight_decomposition_proximity.pow (hx : covering_condition_weight_decomposition_proximity x n) (k : ℕ) : covering_condition_weight_decomposition_proximity (x ^ k) (k * n) := by
  rw [covering_condition_weight_decomposition_proximity, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left hx k
theorem covering_condition_weight_decomposition_proximity.bounded_div_instance (hx : covering_condition_weight_decomposition_proximity x n) (hy : p_adic_field_data y m) (h0 : 0 < y) (h : m ≤ n) : covering_condition_weight_decomposition_proximity (x / y) (n - m) := by
  rw [covering_condition_weight_decomposition_proximity, Nat.le_div_iff_mul_le h0]
  calc 2 ^ (n - m) * y ≤ 2 ^ (n - m) * 2 ^ m := Nat.mul_le_mul_left _ hy
    _ = 2 ^ n := by rw [← pow_add, Nat.sub_add_cancel h]
    _ ≤ x := hx
theorem covering_condition_weight_decomposition_proximity.theta_log_map (x : ℕ) : covering_condition_weight_decomposition_proximity (theta_log_map x) 0 := by
  exact Nat.one_le_pow _ _ (Nat.succ_pos _)

theorem max_add_distrib_right_log2_level_arithmetic_3 (a b c : ℕ) : max a b + c = max (a + c) (b + c) := by
  omega
theorem max_add_distrib_left_log2_level_arithmetic_3 (a b c : ℕ) : c + max a b = max (c + a) (c + b) := by
  omega
theorem max_mul_distrib_left (a b c : ℕ) : c * max a b = max (c * a) (c * b) := by
  exact Nat.mul_max_mul_left c a b |>.symm

macro "mono_tactic" : tactic => `(tactic| repeat' with_reducible first
  | assumption | (apply eq_pow_two.up; assumption) | exact p_adic_field_data.integrable_zero_2 | exact p_adic_field_data.one_2 | exact p_adic_field_data.iterate_R_ge_two | exact p_adic_field_data.self_2 _
  | apply p_adic_field_data.add | apply p_adic_field_data.mul | exact p_adic_field_data.is_pow_two_of_pow _ | apply p_adic_field_data.pow | (apply p_adic_field_data.bounded_div_instance; on_goal 2 => assumption))
macro "h_proximity_mono" : tactic => `(tactic| repeat' with_reducible first
  | assumption | (apply eq_pow_two.lo; assumption) | apply covering_condition_weight_decomposition_proximity.mul | exact covering_condition_weight_decomposition_proximity.is_pow_two_of_pow _ | apply covering_condition_weight_decomposition_proximity.pow)

end entropy_decomposition_determinant.circuit_complexity_encoding.cone_bound_implication_chain
