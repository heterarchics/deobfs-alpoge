import Proofs.seminorm_closure_implications

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds.ex_iterate_growth_bounds

theorem ex_lower_bound_linear (s : ℕ) : s + 2 ≤ ex s :=
  Nat.le_self_pow (by omega) (s + 2)

private theorem square_le_ex_succ_hahn_series_coefficients_and_embeddings (s : ℕ) : (s + 2) ^ 2 ≤ ex s :=
  Nat.pow_le_pow_right (by omega) (by omega)

theorem linear_le_ex (s : ℕ) : 2 * s + 1 ≤ ex s := by
  have := square_le_ex_succ_hahn_series_coefficients_and_embeddings s
  nlinarith

private theorem ex_lower_bound_quadrupled (s : ℕ) : 4 * s + 4 ≤ ex s := by
  have := square_le_ex_succ_hahn_series_coefficients_and_embeddings s
  nlinarith

theorem exponentiation_is_monotone_hahn_series_coefficients_and_embeddings : Monotone ex := by
  intro a b hab
  calc (a + 2) ^ (a + 2) ≤ (b + 2) ^ (a + 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem iterate_ex_strict_mono (g : ℕ) : StrictMono fun k => ex^[k] g := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  simp only [Function.iterate_succ_apply']
  have := ex_lower_bound_linear (ex^[k] g)
  omega

theorem iterate_ex_monotone_hahn_series_coefficients_and_embeddings_3 (g : ℕ) : Monotone fun k => ex^[k] g :=
  (iterate_ex_strict_mono g).monotone

theorem iterate_ex_growth_bound (g : ℕ) {k : ℕ} (hk : 2 ≤ k) : (4 * g + 2) ^ 8 + 2 ≤ ex^[k] g := by
  refine le_trans ?_ (iterate_ex_monotone_hahn_series_coefficients_and_embeddings_3 g hk)
  show (4 * g + 2) ^ 8 + 2 ≤ ex (ex g)
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · decide
  set x := ex g with hx
  have h_exp_lower_bound_2 : 27 ≤ x := by
    calc 27 = 3 ^ 3 := by norm_num
      _ ≤ (g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) _
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : 4 * g + 1 ≤ x := by
    have := square_le_ex_succ_hahn_series_coefficients_and_embeddings g
    nlinarith
  have h1 : (4 * g + 3) ^ 9 ≤ (x + 2) ^ (x + 2) := by
    calc (4 * g + 3) ^ 9 ≤ (x + 2) ^ 9 := Nat.pow_le_pow_left (by omega) _
      _ ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (4 * g + 2) ^ 8 + 2 ≤ (4 * g + 3) ^ 9 := by
    have e1 : (4 * g + 2) ^ 8 ≤ (4 * g + 3) ^ 8 := Nat.pow_le_pow_left (by omega) _
    have e2 : (4 * g + 3) ^ 9 = (4 * g + 3) ^ 8 * (4 * g + 3) := pow_succ _ _
    have eval_one_neg_three_sum_twelve : 1 ≤ (4 * g + 3) ^ 8 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  exact h2.trans h1

theorem iterate_ex_doubling_bound (g : ℕ) {k : ℕ} (hk : 2 ≤ k) : 2 * small g + 1 ≤ 2 ^ ex^[k] g := by
  set n := (4 * g + 2) ^ 4 with hn
  have hs : small g ≤ 2 ^ (n * n) := by
    calc small g = n.factorial := rfl
      _ ≤ n ^ n := Nat.factorial_le_pow n
      _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
      _ = 2 ^ (n * n) := (pow_mul 2 n n).symm
  have hnn : n * n + 2 ≤ ex^[k] g := by
    have := iterate_ex_growth_bound g hk
    have e : n * n = (4 * g + 2) ^ 8 := by rw [hn, ← pow_add]
    omega
  have h1 : 1 ≤ 2 ^ (n * n) := Nat.one_le_two_pow
  calc 2 * small g + 1 ≤ 2 ^ (n * n + 2) := by rw [pow_add]; omega
    _ ≤ 2 ^ ex^[k] g := Nat.pow_le_pow_right (by omega) hnn

theorem iterate_ex_bounded_by_target_ex_iterate_growth_bounds {g k : ℕ} (hk : k ≤ 110 * g + 70) : ex^[k] g < tower_exponential_bound_integral_covering_and_lifting g := by
  have h4 : 256 * g + 340 ≤ ex^[4] g := by
    have a1 := ex_lower_bound_quadrupled g
    have a2 := ex_lower_bound_quadrupled (ex g)
    have a3 := ex_lower_bound_quadrupled (ex (ex g))
    have a_le_t_minus_invR_times_J_with_Q := ex_lower_bound_quadrupled (ex (ex (ex g)))
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    omega
  have h_sub_ne_zero : ex^[4] g ≤ ex^[9] g := iterate_ex_monotone_hahn_series_coefficients_and_embeddings_3 g (by norm_num)
  exact iterate_ex_strict_mono g (show k < ex^[9] g by omega)

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds.ex_iterate_growth_bounds
