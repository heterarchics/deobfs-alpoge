import Proofs.tower_growth_lattice_bound

namespace bounded_height_framework_2.witt_vector_valuation_filtration

private theorem tower_power_monotone {a b : ℕ} (h : a ≤ b) : 2 ^ 2 ^ a ≤ 2 ^ 2 ^ b :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private theorem bound_monotone_in_L (d n : ℕ) {L L' : ℕ} (h : L ≤ L') :
    iterated_growth_function_algebraic_height_bounds_5 d n L ≤ iterated_growth_function_algebraic_height_bounds_5 d n L' := by
  unfold iterated_growth_function_algebraic_height_bounds_5 explicit_constant_formula_witt_vector_valuation_filtration_3
  exact Nat.mul_le_mul_left _ (by omega)

private theorem iterated_growth_lower_bound_witt_vector_valuation_filtration_3 (d n L : ℕ) : L < iterated_growth_function_algebraic_height_bounds_5 d n L := by
  unfold iterated_growth_function_algebraic_height_bounds_5 explicit_constant_formula_witt_vector_valuation_filtration_3
  calc L < L + 8 * (d + 3) + 1 := by omega
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)

private theorem tower_power_upper_bound_witt_vector_valuation_filtration_3 (matrix_reduction_2 : tower_growth_bound_witt_vector_valuation_filtration_3) (d L : ℕ) :
    (tower_level_definition d L + 1) ^ (d + 1) ≤ 2 ^ 2 ^ (L + step_increment_witt_vector_valuation_filtration_3 d) :=
  ((Nat.pow_le_pow_left (by omega) _).trans
    (Nat.pow_le_pow_right (by omega) (by omega))).trans (matrix_reduction_2 d L)

private theorem opaque_sequence_tower_bound (h_transfer_9 : tower_monotone_witt_vector_valuation_filtration_3) (matrix_reduction_2 : tower_growth_bound_witt_vector_valuation_filtration_3) (n d L : ℕ) :
    main_product d n 0 L ≤ 2 ^ 2 ^ (L + step_increment_witt_vector_valuation_filtration_3 d) := by
  have h : main_product d n 0 L ≤ tower_level_definition d L := by
    rw [main_product]
    exact h_transfer_9 d _ _ (tower_power_monotone (Nat.le_add_right L (8 * (d + 3))))
  calc main_product d n 0 L ≤ tower_level_definition d L + 2 := by omega
    _ ≤ (tower_level_definition d L + 2) ^ (d + 3) := Nat.le_self_pow (by omega) _
    _ ≤ _ := matrix_reduction_2 d L

private theorem supremum_product_bound {a b c A s : ℕ} (ha : a ≤ 2 ^ 2 ^ A) (hb : b ≤ 2 ^ 2 ^ A)
    (hc : c ≤ 2 ^ 2 ^ (A + s + 2)) : a * b * c ≤ 2 ^ 2 ^ (A + (s + 1) + 2) := by
  have h_intro_19 : 2 ^ A + 2 ^ A ≤ 2 ^ (A + s + 2) := by
    rw [← two_mul, ← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hTop : 2 ^ (A + (s + 1) + 2) = 2 ^ (A + s + 2) + 2 ^ (A + s + 2) := by
    rw [show A + (s + 1) + 2 = A + s + 2 + 1 by omega, pow_succ]
    ring
  calc a * b * c ≤ 2 ^ 2 ^ A * 2 ^ 2 ^ A * 2 ^ 2 ^ (A + s + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
    _ = 2 ^ (2 ^ A + 2 ^ A + 2 ^ (A + s + 2)) := by rw [← pow_add, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem main_result_chain_implies_product_upper_bound : chain_implies_product_upper_bound := by
  intro h_transfer_9 matrix_reduction_2 d n s
  induction s with
  | zero =>
    intro L
    have h := iterated_growth_lower_bound_witt_vector_valuation_filtration_3 d n (L + (0 + 1) * step_increment_witt_vector_valuation_filtration_3 d)
    exact (opaque_sequence_tower_bound h_transfer_9 matrix_reduction_2 n d L).trans (tower_power_monotone (by omega))
  | succ s ih =>
    intro L
    have h_intro_var_9 : L + step_increment_witt_vector_valuation_filtration_3 d + (s + 1) * step_increment_witt_vector_valuation_filtration_3 d = L + (s + 1 + 1) * step_increment_witt_vector_valuation_filtration_3 d := by
      ring
    have ih_applied := ih (L + step_increment_witt_vector_valuation_filtration_3 d)
    rw [h_intro_var_9] at ih_applied
    have h_step_bound : L + step_increment_witt_vector_valuation_filtration_3 d ≤ L + (s + 1 + 1) * step_increment_witt_vector_valuation_filtration_3 d := by nlinarith
    have h_growth_lower_bound := iterated_growth_lower_bound_witt_vector_valuation_filtration_3 d n (L + (s + 1 + 1) * step_increment_witt_vector_valuation_filtration_3 d)
    rw [main_product]
    exact supremum_product_bound (tower_power_monotone (bound_monotone_in_L d n (by omega)))
      ((tower_power_upper_bound_witt_vector_valuation_filtration_3 matrix_reduction_2 d L).trans (tower_power_monotone (by omega))) ih_applied

end bounded_height_framework_2.witt_vector_valuation_filtration
