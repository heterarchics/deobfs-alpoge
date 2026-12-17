module
public import Proofs.diophantine_approximation_transfer_3

@[expose] public section

namespace bounded_height_framework.V.four_distinct_indices

private theorem tower_three_equals_tower_two_two (x : ℕ) : diophantine_approximation_height_bounds.sub_fin_succ 3 x = 2 ^ 2 ^ 2 ^ x := rfl

private theorem double_exponential_monotone {s t : ℕ} (h : s ≤ t) : 2 ^ 2 ^ s ≤ 2 ^ 2 ^ t :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private theorem iterate_bound_one_step {l t b : ℕ} (hl : 3 ≤ l) (ha : 2 ^ (l + 1) + 2 ≤ 2 ^ 2 ^ t)
    (hb : b ≤ 2 ^ 2 ^ t) : tower_growth_function_number_field_approximation_and_witt_vectors (2 ^ (l + 1)) b ≤ 2 ^ 2 ^ (t + (2 * l + 5)) := by
  have pow_k_eq_16 : 2 ^ 4 ≤ 2 ^ (l + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have eval_sum_result : 2 ^ (l + 1) + 10 ≤ 2 ^ (l + 2) := by rw [pow_succ 2 (l + 1)]; omega
  have hsum : 2 ^ (l + 1) + b + 2 ≤ 2 ^ (2 ^ t + 1) := by rw [pow_succ]; omega
  have exp_nilpotent_intertiner : (2 ^ (l + 1) + 10) ^ 2 ≤ 2 ^ (2 * l + 4) :=
    calc (2 ^ (l + 1) + 10) ^ 2 ≤ (2 ^ (l + 2)) ^ 2 := Nat.pow_le_pow_left eval_sum_result 2
      _ = 2 ^ (2 * l + 4) := by rw [← pow_mul]; ring_nf
  have ht : 2 ^ t + 1 ≤ 2 ^ (t + 1) := by
    have := Nat.one_le_two_pow (n := t)
    rw [pow_succ]; omega
  unfold tower_growth_function_number_field_approximation_and_witt_vectors
  calc (2 ^ (l + 1) + b + 2) ^ (2 ^ (l + 1) + 10) ^ 2
      ≤ (2 ^ (2 ^ t + 1)) ^ (2 ^ (l + 1) + 10) ^ 2 := Nat.pow_le_pow_left hsum _
    _ ≤ (2 ^ (2 ^ t + 1)) ^ 2 ^ (2 * l + 4) := Nat.pow_le_pow_right (by positivity) exp_nilpotent_intertiner
    _ = 2 ^ ((2 ^ t + 1) * 2 ^ (2 * l + 4)) := by rw [← pow_mul]
    _ ≤ 2 ^ (2 ^ (t + 1) * 2 ^ (2 * l + 4)) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ ht)
    _ = 2 ^ 2 ^ (t + (2 * l + 5)) := by rw [← pow_add]; congr 2; omega

private theorem iterate_bound_n_steps {l : ℕ} (hl : 3 ≤ l) : ∀ n t b : ℕ, 2 ^ (l + 1) + 2 ≤ 2 ^ 2 ^ t →
    b ≤ 2 ^ 2 ^ t → (tower_growth_function_number_field_approximation_and_witt_vectors (2 ^ (l + 1)))^[n] b ≤ 2 ^ 2 ^ (t + n * (2 * l + 5))
  | 0, t, b, _, hb => by simpa using hb
  | n + 1, t, b, ha, hb => by
    rw [Function.iterate_succ_apply]
    calc _ ≤ 2 ^ 2 ^ (t + (2 * l + 5) + n * (2 * l + 5)) :=
          iterate_bound_n_steps hl n _ _ (ha.trans (double_exponential_monotone (by omega))) (iterate_bound_one_step hl ha hb)
      _ = _ := by congr 2; ring

private theorem linear_bound_on_c (g : ℕ) :
    20000 * (g + 1) ^ 4 + g + 3 + 9 ^ 9 * (3 * (g + 1) + 3) * (2 * (20000 * (g + 1) ^ 4) + 5) + (2 * g + 5)
      ≤ 10 ^ 15 * (g + 1) ^ 5 := by
  have hq : (g + 1) ^ 4 ≤ (g + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hu : g + 1 ≤ (g + 1) ^ 5 := by
    calc g + 1 = (g + 1) ^ 1 := (pow_one _).symm
      _ ≤ (g + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have house_one_le_one_house_function_and_theta_polynomials : 1 ≤ (g + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have H_product_rule : (3 * (g + 1) + 3) * (2 * (20000 * (g + 1) ^ 4) + 5) ≤ 6 * 40005 * (g + 1) ^ 5 := by
    calc (3 * (g + 1) + 3) * (2 * (20000 * (g + 1) ^ 4) + 5) ≤ (6 * (g + 1)) * (40005 * (g + 1) ^ 4) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 6 * 40005 * (g + 1) ^ 5 := by ring
  have h_det_norm_lower_bound : 9 ^ 9 * (3 * (g + 1) + 3) * (2 * (20000 * (g + 1) ^ 4) + 5) ≤
      9 ^ 9 * (6 * 40005 * (g + 1) ^ 5) := by
    rw [mul_assoc]; exact Nat.mul_le_mul_left _ H_product_rule
  linarith

theorem parameter_inequality_for_approximation_holds : tower_growth_bound_number_field_approximation_and_witt_vectors := by
  intro g
  dsimp only
  have hE := linear_bound_on_c g
  have hl : 3 ≤ 20000 * (g + 1) ^ 4 := by
    have := Nat.one_le_pow 4 (g + 1) (by omega); omega
  generalize 20000 * (g + 1) ^ 4 = l at hl hE ⊢
  have ha : 2 ^ (l + 1) + 2 ≤ 2 ^ 2 ^ (l + g + 3) := by
    have h2 : 2 ≤ 2 ^ (l + 1) := Nat.le_self_pow (by omega) 2
    have hlt : l + 2 ≤ 2 ^ (l + g + 3) :=
      (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    calc 2 ^ (l + 1) + 2 ≤ 2 ^ (l + 2) := by rw [pow_succ 2 (l + 1)]; omega
      _ ≤ 2 ^ 2 ^ (l + g + 3) := Nat.pow_le_pow_right (by norm_num) hlt
  have hb : 2 * 2 ^ 2 ^ g ≤ 2 ^ 2 ^ (l + g + 3) := by
    have hg : 2 ^ g + 1 ≤ 2 ^ (g + 1) := by
      have := Nat.one_le_two_pow (n := g)
      rw [pow_succ]; omega
    calc 2 * 2 ^ 2 ^ g = 2 ^ (2 ^ g + 1) := by rw [pow_succ]; ring
      _ ≤ 2 ^ 2 ^ (g + 1) := Nat.pow_le_pow_right (by norm_num) hg
      _ ≤ 2 ^ 2 ^ (l + g + 3) := double_exponential_monotone        (by omega)
  have one_point_weighted_sum_probabilistic_independence_bounds := iterate_bound_n_steps hl (9 ^ 9 * (3 * (g + 1) + 3)) _ _ ha hb
  rw [Function.iterate_mul] at one_point_weighted_sum_probabilistic_independence_bounds
  generalize ((tower_growth_function_number_field_approximation_and_witt_vectors (2 ^ (l + 1)))^[9 ^ 9])^[3 * (g + 1) + 3] (2 * 2 ^ 2 ^ g) = Z at one_point_weighted_sum_probabilistic_independence_bounds ⊢
  generalize l + g + 3 + 9 ^ 9 * (3 * (g + 1) + 3) * (2 * l + 5) = T at one_point_weighted_sum_probabilistic_independence_bounds hE
  have house_pow_le_pow_house : Z ^ (2 * g + 5) ≤ 2 ^ 2 ^ (T + (2 * g + 5)) :=
    calc Z ^ (2 * g + 5) ≤ (2 ^ 2 ^ T) ^ (2 * g + 5) := Nat.pow_le_pow_left one_point_weighted_sum_probabilistic_independence_bounds _
      _ = 2 ^ (2 ^ T * (2 * g + 5)) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (2 ^ T * 2 ^ (2 * g + 5)) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le)
      _ = 2 ^ 2 ^ (T + (2 * g + 5)) := by rw [← pow_add]
  rw [tower_three_equals_tower_two_two]
  calc 2 ^ Z ^ (2 * g + 5) ≤ 2 ^ 2 ^ 2 ^ (T + (2 * g + 5)) := Nat.pow_le_pow_right (by norm_num) house_pow_le_pow_house
    _ ≤ 2 ^ 2 ^ 2 ^ (10 ^ 15 * (g + 1) ^ 5) :=
        double_exponential_monotone (Nat.pow_le_pow_right (by norm_num) hE)

end bounded_height_framework.V.four_distinct_indices
