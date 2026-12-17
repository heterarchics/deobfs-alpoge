import Proofs.seminorm_closure_implications

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds.ex_iterate_growth_estimates

theorem exponentiation_is_monotone_hahn_series_coefficients_and_embeddings : Monotone ex := by
  intro a b h
  unfold ex
  calc (a + 2) ^ (a + 2) ≤ (b + 2) ^ (a + 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem square_le_ex_succ_hahn_series_coefficients_and_embeddings (n : ℕ) : (n + 2) ^ 2 ≤ ex n := by
  unfold ex
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem linear_le_ex (n : ℕ) : 2 * n + 1 ≤ ex n := by
  have := square_le_ex_succ_hahn_series_coefficients_and_embeddings n
  nlinarith

theorem iterate_ex_monotone_hahn_series_coefficients_and_embeddings_3 (g : ℕ) : Monotone fun k => ex^[k] g := by
  refine monotone_nat_of_le_succ fun k => ?_
  simp only [Function.iterate_succ_apply']
  have := linear_le_ex (ex^[k] g)
  omega

def aux_def_g (g : ℕ) : ℕ := 8 * ex (ex (ex^[20 * (9 * g + 3)] g))

theorem iterate_ex_lower_bound (g : ℕ) : (4 * g + 2) ^ 2 ≤ ex^[20 * (9 * g + 3)] g := by
  have h1 : 4 * g + 2 ≤ ex g := by
    have := square_le_ex_succ_hahn_series_coefficients_and_embeddings g
    nlinarith
  have h2 : (4 * g + 2) ^ 2 ≤ ex^[2] g := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    calc (4 * g + 2) ^ 2 ≤ (ex g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ ex (ex g) := square_le_ex_succ_hahn_series_coefficients_and_embeddings _
  exact h2.trans (iterate_ex_monotone_hahn_series_coefficients_and_embeddings_3 g (show 2 ≤ 20 * (9 * g + 3) by omega))

theorem ex_ex_le_aux_def_g (g : ℕ) : ex (ex (4 * g)) ≤ aux_def_g g := by
  have h : 4 * g ≤ ex^[20 * (9 * g + 3)] g := by
    have := iterate_ex_lower_bound g
    nlinarith
  unfold aux_def_g
  have := exponentiation_is_monotone_hahn_series_coefficients_and_embeddings (exponentiation_is_monotone_hahn_series_coefficients_and_embeddings h)
  omega

theorem eight_sq_le_ex {m : ℕ} (hm : 2 ≤ m) : 8 * (m + 1) ^ 2 ≤ ex m := by
  unfold ex
  have h1 : (m + 2) ^ 4 ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 16 ≤ (m + 2) ^ 2 := by nlinarith
  have h3 : (m + 2) ^ 4 = (m + 2) ^ 2 * (m + 2) ^ 2 := by ring
  nlinarith

theorem iterate_ex_succ (g k : ℕ) : ex^[k + 1] g = ex (ex^[k] g) :=
  Function.iterate_succ_apply' ex k g

theorem ex_ge_two (n : ℕ) : 2 ≤ ex n := by
  unfold ex
  calc 2 ≤ n + 2 := by omega
    _ ≤ (n + 2) ^ (n + 2) := Nat.le_self_pow (by omega) _

theorem factorial_le_ex (n : ℕ) : n.factorial ≤ ex n := by
  unfold ex
  calc n.factorial ≤ n ^ n := Nat.factorial_le_pow n
    _ ≤ (n + 2) ^ n := Nat.pow_le_pow_left (by omega) n
    _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem iterate_nine_lower_bound {g : ℕ} (hg : 0 < g) : 20 * (9 * g + 3) + 5 ≤ ex^[9] g := by
  have h1 : 2 * g + 1 ≤ ex^[1] g := by
    rw [iterate_ex_succ]; exact linear_le_ex g
  have h2 : 8 * (ex^[1] g + 1) ^ 2 ≤ ex^[2] g := by
    rw [iterate_ex_succ g 1]; exact eight_sq_le_ex (by omega)
  have h3 : 8 * (ex^[2] g + 1) ^ 2 ≤ ex^[3] g := by
    rw [iterate_ex_succ g 2]; exact eight_sq_le_ex (by nlinarith)
  have h_sub_ne_zero : ex^[3] g ≤ ex^[9] g := iterate_ex_monotone_hahn_series_coefficients_and_embeddings_3 g (by norm_num)
  nlinarith

theorem iterate_ex_bounded_by_target_ex_iterate_growth_estimates {g k : ℕ} (hg : 0 < g) (hk : k ≤ 20 * (9 * g + 3) + 5) : ex^[k] g ≤ tower_exponential_bound_integral_covering_and_lifting g := by
  unfold tower_exponential_bound_integral_covering_and_lifting
  exact iterate_ex_monotone_hahn_series_coefficients_and_embeddings_3 g (hk.trans (iterate_nine_lower_bound hg))

theorem twice_aux_le_iterate (g : ℕ) :
    2 * aux_def_g g + 1 ≤ ex^[20 * (9 * g + 3) + 3] g := by
  unfold aux_def_g
  have e2 : ex (ex (ex^[20 * (9 * g + 3)] g)) = ex^[20 * (9 * g + 3) + 2] g := by
    rw [iterate_ex_succ, iterate_ex_succ]
  rw [e2, iterate_ex_succ g (20 * (9 * g + 3) + 2)]
  have hm : 2 ≤ ex^[20 * (9 * g + 3) + 2] g := by
    rw [iterate_ex_succ g (20 * (9 * g + 3) + 1)]; exact ex_ge_two _
  have := eight_sq_le_ex hm
  nlinarith

theorem product_le_target {g : ℕ} (hg : 0 < g) :
    5 * ((4 * g + 2) ^ 2 * (2 * aux_def_g g + 1)) ≤ tower_exponential_bound_integral_covering_and_lifting g := by
  set m := ex^[20 * (9 * g + 3) + 3] g with hm
  have hB := twice_aux_le_iterate g
  have hsq : (4 * g + 2) ^ 2 ≤ m :=
    (iterate_ex_lower_bound g).trans (iterate_ex_monotone_hahn_series_coefficients_and_embeddings_3 g (by omega))
  have exponential_inverse_for_level_two : 2 ≤ m := by rw [hm]; exact iterate_ex_succ g _ ▸ ex_ge_two _
  have reduce_polynomial_identity_to_S : 8 * (m + 1) ^ 2 ≤ ex^[20 * (9 * g + 3) + 4] g := by
    rw [iterate_ex_succ]; exact eight_sq_le_ex exponential_inverse_for_level_two
  have H_product_rule : (4 * g + 2) ^ 2 * (2 * aux_def_g g + 1) ≤ m * m := Nat.mul_le_mul hsq hB
  calc 5 * ((4 * g + 2) ^ 2 * (2 * aux_def_g g + 1)) ≤ 8 * (m + 1) ^ 2 := by nlinarith
    _ ≤ ex^[20 * (9 * g + 3) + 4] g := reduce_polynomial_identity_to_S
    _ ≤ tower_exponential_bound_integral_covering_and_lifting g := iterate_ex_bounded_by_target_ex_iterate_growth_estimates hg (by omega)

theorem ex_aux_times_small_le_target {g : ℕ} (hg : 0 < g) : (ex (aux_def_g g) + 2) * (small g + 1) ≤ tower_exponential_bound_integral_covering_and_lifting g := by
  have etale_lifting_3 := twice_aux_le_iterate g
  set k := 20 * (9 * g + 3) with hk
  have hB : aux_def_g g ≤ ex^[k + 3] g := by omega
  have h_iterate_bound_8 : ex (aux_def_g g) ≤ ex^[k + 4] g := by
    rw [iterate_ex_succ]; exact exponentiation_is_monotone_hahn_series_coefficients_and_embeddings hB
  have hs0 : 2 ≤ ex^[k] g := by
    obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [hk', iterate_ex_succ]; exact ex_ge_two _
  have hsq : (4 * g + 2) ^ 2 ≤ ex^[k] g := iterate_ex_lower_bound g
  have h4 : (4 * g + 2) ^ 4 ≤ ex^[k + 1] g := by
    rw [iterate_ex_succ]
    have := eight_sq_le_ex hs0
    have e : (4 * g + 2) ^ 4 = (4 * g + 2) ^ 2 * (4 * g + 2) ^ 2 := by ring
    have := Nat.mul_le_mul hsq hsq
    nlinarith
  have h_j_bound_5 : small g ≤ ex^[k + 4] g := by
    unfold small
    calc ((4 * g + 2) ^ 4).factorial ≤ ex ((4 * g + 2) ^ 4) := factorial_le_ex _
      _ ≤ ex (ex^[k + 1] g) := exponentiation_is_monotone_hahn_series_coefficients_and_embeddings h4
      _ = ex^[k + 2] g := (iterate_ex_succ g (k + 1)).symm
      _ ≤ ex^[k + 4] g := iterate_ex_monotone_hahn_series_coefficients_and_embeddings_3 g (by omega)
  set m := ex^[k + 4] g with hm
  have exponential_inverse_for_level_two : 2 ≤ m := by rw [hm]; exact iterate_ex_succ g _ ▸ ex_ge_two _
  have reduce_polynomial_identity_to_S : 8 * (m + 1) ^ 2 ≤ ex^[k + 5] g := by
    rw [iterate_ex_succ]; exact eight_sq_le_ex exponential_inverse_for_level_two
  have H_product_rule : (ex (aux_def_g g) + 2) * (small g + 1) ≤ (m + 2) * (m + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  calc (ex (aux_def_g g) + 2) * (small g + 1) ≤ 8 * (m + 1) ^ 2 := by nlinarith
    _ ≤ ex^[k + 5] g := reduce_polynomial_identity_to_S
    _ ≤ tower_exponential_bound_integral_covering_and_lifting g := iterate_ex_bounded_by_target_ex_iterate_growth_estimates hg (by omega)

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds.ex_iterate_growth_estimates
