import Proofs.field_jacobian_criterion

namespace bounded_height_framework.field_jacobian_criterion_main
open bounded_height_framework.V.four_distinct_indices

section power_lift_condition
variable {M x y i j : ℕ}

private theorem nat_sum_power_bound (hM : 2 ≤ M) (hx : x ≤ M ^ i) (hy : y ≤ M ^ j) :
    x + y ≤ M ^ (max i j + 1) := by
  have h1 : M ^ i ≤ M ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : M ^ j ≤ M ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have h3 : 2 * M ^ max i j ≤ M ^ max i j * M := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ hM
  rw [pow_succ]
  omega

private theorem power_pi_bound (hx : x ≤ M ^ i) (hy : y ≤ M ^ j) : x * y ≤ M ^ (i + j) :=
  (pow_add M i j).symm ▸ Nat.mul_le_mul hx hy

private theorem pow_le_pow_of_le_mul (hx : x ≤ M ^ i) (j : ℕ) : x ^ j ≤ M ^ (i * j) :=
  (pow_mul M i j).symm ▸ Nat.pow_le_pow_left hx j

end power_lift_condition

section iterative_sequence_structure
variable {a s : ℕ} {G : ℕ → ℕ}

private theorem growth_function_self_le (hG : dominates_tower a G) {b x E : ℕ} (hE : E ≤ 100) (hx : x ≤ (a + b + 2) ^ E) :
    x ≤ G b := by
  have lam_ge_hundred : 100 ≤ (a + 10) ^ 2 := by
    have := Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2
    norm_num at this ⊢
    exact this
  calc x ≤ (a + b + 2) ^ E := hx
    _ ≤ (a + b + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) (hE.trans lam_ge_hundred)
    _ ≤ G b := hG.2 b

private theorem iterate_grow_dominates_power (hG : dominates_tower a G) {x E : ℕ} (i : ℕ) (hE : E ≤ 100)
    (hx : x ≤ (a + G^[i] s + 2) ^ E) : x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact growth_function_self_le hG hE hx

private theorem iterate_grow_monotone_number_field_approximation_and_witt_vectors (hG : dominates_tower a G) : Monotone fun i => G^[i] s := by
  refine monotone_nat_of_le_succ fun i => iterate_grow_dominates_power hG i (E := 1) (by norm_num) ?_
  rw [pow_one]
  omega

private theorem iterate_bound_step_number_field_approximation_and_witt_vectors (hG : dominates_tower a G) {x i : ℕ} (hx : x ≤ G^[i] s) : G x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem g_on_full_set_upper_bound {x i : ℕ} (hx : x ≤ G^[i] s) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem succ_le_iterate_bound_pow1 {x i : ℕ} (hx : x ≤ G^[i] s) : x + 1 ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem iterate_bound_via_a {x i : ℕ} (hx : x ≤ a) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem le_four_implies_le_pow2 {x i : ℕ} (hx : x ≤ 4) : x ≤ (a + G^[i] s + 2) ^ 2 := by
  have := Nat.pow_le_pow_left (show 2 ≤ a + G^[i] s + 2 by omega) 2
  norm_num at this
  omega

private theorem eight_le_pow3_iterate {i : ℕ} : 8 ≤ (a + G^[i] s + 2) ^ 3 := by
  have := Nat.pow_le_pow_left (show 2 ≤ a + G^[i] s + 2 by omega) 3
  norm_num at this
  exact this

end iterative_sequence_structure

theorem growth_bound_condition_consequence : growth_bound_condition_field_jacobian_criterion_main := by
  intro a G G' hS s n k c N hn hk hc hN
  have hG : dominates_tower a G := hS.1
  have mono := iterate_grow_monotone_number_field_approximation_and_witt_vectors (s := s) hG
  have hs0 : s ≤ G^[0] s := le_rfl
  have transition_matrix_existence : k ≤ G^[0] s := hk
  have h_iterate_bound_16 : s + a ≤ G^[1] s :=
    iterate_grow_dominates_power hG 0 (by norm_num) (nat_sum_power_bound (by omega) (g_on_full_set_upper_bound hs0) (iterate_bound_via_a le_rfl))
  have h_iterate_bound_3 : s + n * k ≤ G^[1] s :=
    iterate_grow_dominates_power hG 0 (by norm_num) (nat_sum_power_bound (by omega) (g_on_full_set_upper_bound hs0)
      (power_pi_bound (iterate_bound_via_a hn) (g_on_full_set_upper_bound transition_matrix_existence)))
  have iterate_bound_step : G (s + a) ≤ G^[2] s := iterate_bound_step_number_field_approximation_and_witt_vectors hG h_iterate_bound_16
  have h_iterate_bound_5 : G (s + n * k) ≤ G^[2] s := iterate_bound_step_number_field_approximation_and_witt_vectors hG h_iterate_bound_3
  have h_iterate_bound_18 : s + a ≤ G^[2] s := h_iterate_bound_16.trans (mono (by norm_num))
  have transfer_prop_a : k ≤ G^[2] s := transition_matrix_existence.trans (mono (by norm_num))
  have etale_lifting : 2 ≤ a + G^[2] s + 2 := by omega
  have p1 : 1 ≤ (a + G^[2] s + 2) ^ 0 := by simp
  have pS := g_on_full_set_upper_bound (a := a) h_iterate_bound_18
  have h_succ_iterate_bound := succ_le_iterate_bound_pow1 (a := a) h_iterate_bound_18
  have section_map_morphism_pullback := g_on_full_set_upper_bound (a := a) iterate_bound_step
  have ta := power_pi_bound section_map_morphism_pullback (pow_le_pow_of_le_mul h_succ_iterate_bound 2)
  have complex_analytic_bound := nat_sum_power_bound etale_lifting (nat_sum_power_bound etale_lifting p1 ta) (power_pi_bound pS h_succ_iterate_bound)
  have cartan_element_bracket_action := nat_sum_power_bound etale_lifting (power_pi_bound h_succ_iterate_bound complex_analytic_bound) ta
  have hq3 : V.algebraic_independence_bounding.matrix_word_data.ideal_scaling_transfer.height_bound_coefficient_height_bounds_evaluation G (s + a) + (s + a) + n * k ≤ G^[3] s :=
    iterate_grow_dominates_power hG 2 (by norm_num) (nat_sum_power_bound etale_lifting (nat_sum_power_bound etale_lifting cartan_element_bracket_action pS)
      (power_pi_bound (iterate_bound_via_a hn) (g_on_full_set_upper_bound transfer_prop_a)))
  have g_shift_bound : G (s + n * k) + (s + a) ≤ G^[3] s :=
    iterate_grow_dominates_power hG 2 (by norm_num) (nat_sum_power_bound etale_lifting (g_on_full_set_upper_bound h_iterate_bound_5) pS)
  have ideal_power_membership : N ≤ G^[4] s := hN.trans (iterate_bound_step_number_field_approximation_and_witt_vectors hG hq3)
  have h_iterate_bound_13 : G (G (s + n * k) + (s + a)) ≤ G^[4] s := iterate_bound_step_number_field_approximation_and_witt_vectors hG g_shift_bound
  have h_iterate_bound : s + a ≤ G^[4] s := h_iterate_bound_16.trans (mono (by norm_num))
  have h_iterate_bound_12 : G (s + n * k) ≤ G^[4] s := h_iterate_bound_5.trans (mono (by norm_num))
  have h_matroid_closure : s ≤ G^[4] s := hs0.trans (mono (by norm_num))
  have h_c_sq_bound : c ≤ G^[4] s := hc.trans (hs0.trans (mono (by norm_num)))
  have galois_sum_bound_prop : 2 ≤ a + G^[4] s + 2 := by omega
  have r1 : 1 ≤ (a + G^[4] s + 2) ^ 0 := by simp
  have succ_le_iterate_pow1 := succ_le_iterate_bound_pow1 (a := a) h_iterate_bound
  have rank_bound_height_bound_monomial_system := g_on_full_set_upper_bound (a := a) ideal_power_membership
  have complex_expr : G (G (s + n * k) + (s + a)) + N + (s + a + 1) ^ 4 + G (s + n * k) +
      8 * (s + a + 1) ^ 2 ≤ G^[5] s :=
    iterate_grow_dominates_power hG 4 (by norm_num) (nat_sum_power_bound galois_sum_bound_prop (nat_sum_power_bound galois_sum_bound_prop (nat_sum_power_bound galois_sum_bound_prop
      (nat_sum_power_bound galois_sum_bound_prop (g_on_full_set_upper_bound h_iterate_bound_13) rank_bound_height_bound_monomial_system) (pow_le_pow_of_le_mul succ_le_iterate_pow1 4)) (g_on_full_set_upper_bound h_iterate_bound_12))
      (power_pi_bound eight_le_pow3_iterate (pow_le_pow_of_le_mul succ_le_iterate_pow1 2)))
  have bound_iterate : c + 3 + (4 * N + 1) * s + 1 ≤ G^[5] s :=
    iterate_grow_dominates_power hG 4 (by norm_num) (nat_sum_power_bound galois_sum_bound_prop (nat_sum_power_bound galois_sum_bound_prop (nat_sum_power_bound galois_sum_bound_prop (g_on_full_set_upper_bound h_c_sq_bound)
      (le_four_implies_le_pow2 (by norm_num))) (power_pi_bound (nat_sum_power_bound galois_sum_bound_prop
        (power_pi_bound (le_four_implies_le_pow2 (by norm_num)) rank_bound_height_bound_monomial_system) r1) (g_on_full_set_upper_bound h_matroid_closure))) r1)
  have h_iterate_bound_20 := iterate_bound_step_number_field_approximation_and_witt_vectors hG complex_expr
  have iterate_bound_2 : c + 3 + (4 * N + 1) * s + 1 ≤ G^[6] s := bound_iterate.trans (mono (by norm_num))
  have h7 := iterate_grow_dominates_power hG 6 (by norm_num) (nat_sum_power_bound (by omega) (g_on_full_set_upper_bound h_iterate_bound_20) (g_on_full_set_upper_bound iterate_bound_2))
  exact (h7.trans (mono (by norm_num : 7 ≤ 9))).trans (hS.2 s)

end bounded_height_framework.field_jacobian_criterion_main
