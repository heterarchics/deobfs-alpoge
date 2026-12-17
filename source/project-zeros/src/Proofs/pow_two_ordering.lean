module
public import Proofs.function_encoding_boundedness

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.cone_bound_implication_chain

def le_pow_two (x n : ℕ) : Prop := x ≤ 2 ^ n
def ge_pow_two (x n : ℕ) : Prop := 2 ^ n ≤ x
def eq_pow_two (x n : ℕ) : Prop := x = 2 ^ n

variable {x y n m : ℕ}

theorem eq_pow_two.up (h : eq_pow_two x n) : le_pow_two x n := by
  exact h.le
theorem eq_pow_two.lo (h : eq_pow_two x n) : ge_pow_two x n := by
  exact h.ge

theorem integral_lub_minimal (hx : le_pow_two x n) (hy : ge_pow_two y m) (h : n ≤ m) : x ≤ y := by
  exact hx.trans ((Nat.pow_le_pow_right two_pos h).trans hy)
theorem lt_of_lt_x (hx : le_pow_two x n) (hy : ge_pow_two y m) (h : n < m) : x < y := by
  exact hx.trans_lt ((Nat.pow_lt_pow_right one_lt_two h).trans_le hy)
theorem le_pow_two.mono (hx : le_pow_two x n) (h : n ≤ m) : le_pow_two x m := by
  exact hx.trans (Nat.pow_le_pow_right two_pos h)
theorem ge_pow_two.mono (hx : ge_pow_two x n) (h : m ≤ n) : ge_pow_two x m := by
  exact (Nat.pow_le_pow_right two_pos h).trans hx
theorem le_pow_two.monotone_first (hy : le_pow_two y n) (h : x ≤ y) : le_pow_two x n := by
  exact h.trans hy
theorem ge_pow_two.monotone_first (hx : ge_pow_two x n) (h : x ≤ y) : ge_pow_two y n := by
  exact hx.trans h

theorem le_pow_two.zero_2 : le_pow_two 0 0 := by
  exact Nat.zero_le _
theorem le_pow_two.stab_one : le_pow_two 1 0 := by
  exact le_rfl
theorem le_pow_two.iterate_reduction : le_pow_two 2 1 := by
  exact le_rfl
theorem le_pow_two.self_2 (n : ℕ) : le_pow_two (OfNat.ofNat n) (OfNat.ofNat n) := by
  exact (Nat.lt_two_pow_self).le
theorem le_pow_two.is_pow_two_of_pow (n : ℕ) : le_pow_two (2 ^ n) n := by
  exact le_rfl
theorem le_pow_two.add (hx : le_pow_two x n) (hy : le_pow_two y m) : le_pow_two (x + y) (max n m + 1) := by
  have h1 := hx.mono (le_max_left n m)
  have h2 := hy.mono (le_max_right n m)
  unfold le_pow_two at *
  rw [pow_succ]
  omega
theorem le_pow_two.mul (hx : le_pow_two x n) (hy : le_pow_two y m) : le_pow_two (x * y) (n + m) := by
  rw [le_pow_two, pow_add]
  exact Nat.mul_le_mul hx hy
theorem le_pow_two.pow (hx : le_pow_two x n) (k : ℕ) : le_pow_two (x ^ k) (k * n) := by
  rw [le_pow_two, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left hx k
theorem le_pow_two.rescale_2 (hx : le_pow_two x n) (hy : ge_pow_two y m) : le_pow_two (x / y) (n - m) := by
  rcases Nat.eq_zero_or_pos y with rfl | hy0
  · simp [le_pow_two]
  refine Nat.div_le_of_le_mul (hx.trans ?_)
  calc 2 ^ n ≤ 2 ^ (m + (n - m)) := Nat.pow_le_pow_right two_pos (by omega)
    _ = 2 ^ m * 2 ^ (n - m) := pow_add _ _ _
    _ ≤ y * 2 ^ (n - m) := Nat.mul_le_mul_right _ hy
theorem le_pow_two.log_le_sqrt_bound (hx : le_pow_two x n) : Nat.log 2 x ≤ n := by
  calc Nat.log 2 x ≤ Nat.log 2 (2 ^ n) := Nat.log_mono_right hx
    _ = n := Nat.log_pow one_lt_two n
theorem le_pow_two.is_pow_of_succ (hx : le_pow_two x n) (hn : le_pow_two (n + 1) m) : le_pow_two (is_pow_of_succ x) (3 * m) := by
  have h : Nat.log 2 x + 1 ≤ 2 ^ m := (Nat.succ_le_succ hx.log_le_sqrt_bound).trans hn
  rw [le_pow_two, entropy_decomposition_determinant.circuit_complexity_encoding.is_pow_of_succ, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left h 3

theorem ge_pow_two.is_pow_two_of_one_le (h : 1 ≤ x) : ge_pow_two x 0 := by
  exact h
theorem ge_pow_two.u0_lower_bound (h : ge_pow_two x n) : 1 ≤ x := by
  exact (Nat.one_le_two_pow).trans h
theorem ge_pow_two.is_pow_two_of_pow (n : ℕ) : ge_pow_two (2 ^ n) n := by
  exact le_rfl
theorem ge_pow_two.mul (hx : ge_pow_two x n) (hy : ge_pow_two y m) : ge_pow_two (x * y) (n + m) := by
  rw [ge_pow_two, pow_add]
  exact Nat.mul_le_mul hx hy
theorem ge_pow_two.pow (hx : ge_pow_two x n) (k : ℕ) : ge_pow_two (x ^ k) (k * n) := by
  rw [ge_pow_two, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left hx k
theorem ge_pow_two.rescale_2 (hx : ge_pow_two x n) (hy : le_pow_two y m) (h0 : 0 < y) (h : m ≤ n) : ge_pow_two (x / y) (n - m) := by
  rw [ge_pow_two, Nat.le_div_iff_mul_le h0]
  calc 2 ^ (n - m) * y ≤ 2 ^ (n - m) * 2 ^ m := Nat.mul_le_mul_left _ hy
    _ = 2 ^ n := by rw [← pow_add, Nat.sub_add_cancel h]
    _ ≤ x := hx
theorem ge_pow_two.is_pow_of_succ (x : ℕ) : ge_pow_two (is_pow_of_succ x) 0 := by
  exact Nat.one_le_pow _ _ (Nat.succ_pos _)

theorem max_add_distrib_right_log2_level_arithmetic_3 (a b c : ℕ) : max a b + c = max (a + c) (b + c) := by
  omega
theorem max_add_distrib_left_log2_level_arithmetic_3 (a b c : ℕ) : c + max a b = max (c + a) (c + b) := by
  omega
theorem max_mul_distrib_left (a b c : ℕ) : c * max a b = max (c * a) (c * b) := by
  exact Nat.mul_max_mul_left c a b |>.symm

macro "mono_tactic" : tactic => `(tactic| repeat' with_reducible first
  | assumption | (apply eq_pow_two.up; assumption) | exact le_pow_two.zero_2 | exact le_pow_two.stab_one | exact le_pow_two.iterate_reduction | exact le_pow_two.self_2 _
  | apply le_pow_two.add | apply le_pow_two.mul | exact le_pow_two.is_pow_two_of_pow _ | apply le_pow_two.pow | (apply le_pow_two.rescale_2; on_goal 2 => assumption))
macro "h_proximity_mono" : tactic => `(tactic| repeat' with_reducible first
  | assumption | (apply eq_pow_two.lo; assumption) | apply ge_pow_two.mul | exact ge_pow_two.is_pow_two_of_pow _ | apply ge_pow_two.pow)

end entropy_decomposition_determinant.circuit_complexity_encoding.cone_bound_implication_chain
