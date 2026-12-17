import Proofs.bounded_poly_representation

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds.exponential_lower_bounds.ex_basic_lower_bounds
open bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting

theorem ex_lower_bound_quadratic_ex_basic_lower_bounds (s : ℕ) : (s + 2) ^ 2 ≤ ex s :=
  Nat.pow_le_pow_right (by omega) (by omega)

theorem ex_lower_bound_linear_8 (s : ℕ) : 8 * s ≤ ex s := by
  have h : 8 * s ≤ (s + 2) ^ 2 := by
    zify
    nlinarith [sq_nonneg ((s : ℤ) - 2)]
  exact le_trans h (ex_lower_bound_quadratic_ex_basic_lower_bounds s)

theorem linear_le_ex (s : ℕ) : 2 * s + 1 ≤ ex s := by
  have := ex_lower_bound_quadratic_ex_basic_lower_bounds s
  nlinarith

theorem n_lt_ex_n (s : ℕ) : s < ex s := by
  have := linear_le_ex s
  omega

theorem square_le_ex_succ_hahn_series_coefficients_and_embeddings (s : ℕ) : s ^ 2 ≤ ex s :=
  le_trans (Nat.pow_le_pow_left (by omega) 2) (ex_lower_bound_quadratic_ex_basic_lower_bounds s)

theorem ex_lower_bound_exponential (s : ℕ) : 2 ^ s ≤ ex s :=
  le_trans (Nat.pow_le_pow_left (by omega) s) (Nat.pow_le_pow_right (by omega) (by omega))

theorem factorial_le_ex (s : ℕ) : s.factorial ≤ ex s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [ex]
  · exact le_trans (Nat.factorial_le_pow s)
      (le_trans (Nat.pow_le_pow_left (by omega) s) (Nat.pow_le_pow_right (by omega) (by omega)))

theorem exp_function_monotone : Monotone ex := fun a b h =>
  le_trans (Nat.pow_le_pow_left (by omega) (a + 2)) (Nat.pow_le_pow_right (by omega) (by omega))

theorem exp_iterate_monotone (n : ℕ) : Monotone ex^[n] := exp_function_monotone.iterate n

theorem add_le_exp_iterate (n s : ℕ) : n + s ≤ ex^[n] s := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have := ih (ex s)
    have := n_lt_ex_n s
    omega

theorem exp_iterate_monotone_in_n {m n : ℕ} (h : m ≤ n) (s : ℕ) : ex^[m] s ≤ ex^[n] s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Function.iterate_add_apply]
  exact exp_iterate_monotone m (le_trans (Nat.le_add_left s k) (add_le_exp_iterate k s))

theorem quadratic_le_exp_iterate_two (g : ℕ) : (4 * g + 2) ^ 2 ≤ ex^[2] g := by
  have h1 : 4 * g + 2 ≤ ex g := by
    have := ex_lower_bound_quadratic_ex_basic_lower_bounds g
    nlinarith
  calc (4 * g + 2) ^ 2 ≤ ex g ^ 2 := Nat.pow_le_pow_left h1 2
    _ ≤ ex (ex g) := square_le_ex_succ_hahn_series_coefficients_and_embeddings _
    _ = ex^[2] g := rfl

theorem small_le_exp_iterate_four (g : ℕ) : small g ≤ ex^[4] g := by
  have h2 := quadratic_le_exp_iterate_two g
  have h4 : (4 * g + 2) ^ 4 ≤ ex^[3] g := by
    calc (4 * g + 2) ^ 4 = ((4 * g + 2) ^ 2) ^ 2 := by ring
      _ ≤ (ex^[2] g) ^ 2 := Nat.pow_le_pow_left h2 2
      _ ≤ ex (ex^[2] g) := square_le_ex_succ_hahn_series_coefficients_and_embeddings _
      _ = ex^[3] g := (Function.iterate_succ_apply' ex 2 g).symm
  calc small g = ((4 * g + 2) ^ 4).factorial := rfl
    _ ≤ (ex^[3] g).factorial := Nat.factorial_le h4
    _ ≤ ex (ex^[3] g) := factorial_le_ex _
    _ = ex^[4] g := (Function.iterate_succ_apply' ex 3 g).symm

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds.exponential_lower_bounds.ex_basic_lower_bounds
