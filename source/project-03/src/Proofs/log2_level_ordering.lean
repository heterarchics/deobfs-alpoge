module

public import Proofs.circuit_complexity_encoding_9

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.cone_bound_implication_chain

def le_pow_two (x n : ℕ) : Prop := x ≤ 2 ^ n
def ge_pow_two (x n : ℕ) : Prop := 2 ^ n ≤ x
def eq_pow_two (x n : ℕ) : Prop := x = 2 ^ n

variable {x y n m : ℕ}

theorem eq_pow_two.up (h : eq_pow_two x n) : le_pow_two x n := le_of_eq h
theorem eq_pow_two.lo (h : eq_pow_two x n) : ge_pow_two x n := ge_of_eq h

theorem le_of_log_le_log (hx : le_pow_two x n) (hy : ge_pow_two y m) (h : n ≤ m) : x ≤ y :=
  (hx.trans (Nat.pow_le_pow_right two_pos h)).trans hy
theorem lt_of_log_lt_log (hx : le_pow_two x n) (hy : ge_pow_two y m) (h : n < m) : x < y :=
  (Nat.lt_of_le_of_lt hx (Nat.pow_lt_pow_right one_lt_two h)).trans_le hy
theorem le_pow_two.mono (hx : le_pow_two x n) (h : n ≤ m) : le_pow_two x m := hx.trans (Nat.pow_le_pow_right two_pos h)
theorem ge_pow_two.mono (hx : ge_pow_two x n) (h : m ≤ n) : ge_pow_two x m := (Nat.pow_le_pow_right two_pos h).trans hx
theorem le_pow_two.weight_dominate (hy : le_pow_two y n) (h : x ≤ y) : le_pow_two x n := h.trans hy
theorem ge_pow_two.weight_dominate (hx : ge_pow_two x n) (h : x ≤ y) : ge_pow_two y n := hx.trans h

theorem le_pow_two.zero_2 : le_pow_two 0 0 := Nat.zero_le _
theorem le_pow_two.one_2 : le_pow_two 1 0 := le_rfl
theorem le_pow_two.computable_binary_composition_computable_function_closure_5 : le_pow_two 2 1 := le_rfl
theorem le_pow_two.log_level_self (n : ℕ) : le_pow_two (OfNat.ofNat n) (OfNat.ofNat n) := Nat.lt_two_pow_self.le
theorem le_pow_two.log_level_pow_two (n : ℕ) : le_pow_two (2 ^ n) n := le_rfl
theorem le_pow_two.add (hx : le_pow_two x n) (hy : le_pow_two y m) : le_pow_two (x + y) (max n m + 1) := by
  have := hx.mono (le_max_left n m)
  have := hy.mono (le_max_right n m)
  unfold le_pow_two at *
  omega
theorem le_pow_two.mul (hx : le_pow_two x n) (hy : le_pow_two y m) : le_pow_two (x * y) (n + m) := (Nat.mul_le_mul hx hy).trans_eq (pow_add ..).symm
theorem le_pow_two.pow (hx : le_pow_two x n) (k : ℕ) : le_pow_two (x ^ k) (k * n) :=
  (Nat.pow_le_pow_left hx k).trans_eq (pow_mul' ..).symm
theorem le_pow_two.div_at_succ (hx : le_pow_two x n) (hy : ge_pow_two y m) : le_pow_two (x / y) (n - m) := by
  refine Nat.div_le_of_le_mul (hx.trans ?_)
  calc 2 ^ n ≤ 2 ^ (m + (n - m)) := Nat.pow_le_pow_right two_pos (by omega)
    _ ≤ y * 2 ^ (n - m) := by rw [pow_add]; exact Nat.mul_le_mul_right _ hy
theorem le_pow_two.log2_le_level (hx : le_pow_two x n) : Nat.log 2 x ≤ n := (Nat.log_mono_right hx).trans_eq (Nat.log_pow one_lt_two n)
theorem le_pow_two.log_cubed_bound (hx : le_pow_two x n) (hn : le_pow_two (n + 1) m) : le_pow_two (log_cubed_bound x) (3 * m) :=
  (hn.weight_dominate (Nat.succ_le_succ hx.log2_le_level)).pow 3

theorem ge_pow_two.divisibility_base_case (h : 1 ≤ x) : ge_pow_two x 0 := h
theorem ge_pow_two.to_nat_primrec (h : ge_pow_two x n) : 1 ≤ x := (Nat.two_pow_pos n).trans_le h
theorem ge_pow_two.log_level_pow_two (n : ℕ) : ge_pow_two (2 ^ n) n := le_rfl
theorem ge_pow_two.mul (hx : ge_pow_two x n) (hy : ge_pow_two y m) : ge_pow_two (x * y) (n + m) := (pow_add ..).trans_le (Nat.mul_le_mul hx hy)
theorem ge_pow_two.pow (hx : ge_pow_two x n) (k : ℕ) : ge_pow_two (x ^ k) (k * n) :=
  (pow_mul' ..).trans_le (Nat.pow_le_pow_left hx k)
theorem ge_pow_two.div_at_succ (hx : ge_pow_two x n) (hy : le_pow_two y m) (h0 : 0 < y) (h : m ≤ n) : ge_pow_two (x / y) (n - m) := by
  refine (Nat.le_div_iff_mul_le h0).2 (le_trans ?_ hx)
  calc 2 ^ (n - m) * y ≤ 2 ^ (n - m) * 2 ^ m := Nat.mul_le_mul_left _ hy
    _ = 2 ^ n := by rw [← pow_add, Nat.sub_add_cancel h]
theorem ge_pow_two.log_cubed_bound (x : ℕ) : ge_pow_two (log_cubed_bound x) 0 := Nat.one_le_pow _ _ (Nat.succ_pos _)

theorem max_add_distrib_right_log2_level_arithmetic_2 (a b c : ℕ) : max a b + c = max (a + c) (b + c) := by omega
theorem max_add_distrib_left_log2_level_arithmetic_2 (a b c : ℕ) : c + max a b = max (c + a) (c + b) := by omega
theorem max_mul_distrib_log2_level_arithmetic (a b c : ℕ) : c * max a b = max (c * a) (c * b) := (Nat.mul_max_mul_left ..).symm

macro "mono_tactic" : tactic => `(tactic| repeat' with_reducible first
  | assumption | (apply eq_pow_two.up; assumption) | exact le_pow_two.zero_2 | exact le_pow_two.one_2 | exact le_pow_two.computable_binary_composition_computable_function_closure_5 | exact le_pow_two.log_level_self _
  | apply le_pow_two.add | apply le_pow_two.mul | exact le_pow_two.log_level_pow_two _ | apply le_pow_two.pow | (apply le_pow_two.div_at_succ; on_goal 2 => assumption))
macro "h_proximity_mono" : tactic => `(tactic| repeat' with_reducible first
  | assumption | (apply eq_pow_two.lo; assumption) | apply ge_pow_two.mul | exact ge_pow_two.log_level_pow_two _ | apply ge_pow_two.pow)

end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.cone_bound_implication_chain
