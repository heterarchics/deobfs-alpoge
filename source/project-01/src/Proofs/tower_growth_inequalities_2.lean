import Proofs.height_bound_conjectures

namespace bounded_height_framework_2.additive_point_functor.tower_growth_height_inequalities
open bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices
open diophantine_approximation_height_bounds (is_scalar_tower_map)

private theorem pow_le_exp (c n : ℕ) : c ^ n ≤ 2 ^ (c * n) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := c)).le n

private theorem tower_bound_by_f2_scaled (g : ℕ) :
    (g + 1 + g + 2) ^ (g + 1 + 11) ^ (2 * (9 ^ (2 + 1) + 9 ^ (2 + 1))) ≤
      is_scalar_tower_map 2 (2918 * (g + 12)) := by
  have hb : g + 1 + g + 2 ≤ (g + 12) ^ 2 := by nlinarith
  have he : (g + 1 + 11) ^ (2 * (9 ^ (2 + 1) + 9 ^ (2 + 1))) = (g + 12) ^ 2916 := by
    norm_num
  rw [he]
  calc (g + 1 + g + 2) ^ (g + 12) ^ 2916 ≤ 2 ^ ((g + 1 + g + 2) * (g + 12) ^ 2916) :=
        pow_le_exp _ _
    _ ≤ 2 ^ ((g + 12) ^ 2918) := by
        apply Nat.pow_le_pow_right (by norm_num)
        calc (g + 1 + g + 2) * (g + 12) ^ 2916 ≤ (g + 12) ^ 2 * (g + 12) ^ 2916 :=
              Nat.mul_le_mul_right _ hb
          _ = (g + 12) ^ 2918 := by rw [← pow_add]
    _ ≤ 2 ^ 2 ^ ((g + 12) * 2918) :=
        Nat.pow_le_pow_right (by norm_num) (pow_le_exp _ _)
    _ = is_scalar_tower_map 2 (2918 * (g + 12)) := by simp [is_scalar_tower_map, mul_comm]

private theorem f_h_monotone (h : ℕ) {x y : ℕ} (hxy : x ≤ y) : is_scalar_tower_map h x ≤ is_scalar_tower_map h y := by
  induction h with
  | zero => simpa [is_scalar_tower_map] using hxy
  | succ h ih => simpa [is_scalar_tower_map] using Nat.pow_le_pow_right (by norm_num) ih

private theorem f2_times_f3_le_f3_succ {c Y : ℕ} (hc : c ≤ is_scalar_tower_map 2 Y) :
    c * is_scalar_tower_map 3 Y ≤ is_scalar_tower_map 3 (Y + 1) := by
  have h3 : is_scalar_tower_map 3 Y = 2 ^ is_scalar_tower_map 2 Y := by simp [is_scalar_tower_map]
  have h_g3_fixed : is_scalar_tower_map 3 (Y + 1) = 2 ^ 2 ^ 2 ^ (Y + 1) := by simp [is_scalar_tower_map]
  have h2 : is_scalar_tower_map 2 Y = 2 ^ 2 ^ Y := by simp [is_scalar_tower_map]
  rw [h3, h_g3_fixed]
  calc c * 2 ^ is_scalar_tower_map 2 Y ≤ 2 ^ c * 2 ^ is_scalar_tower_map 2 Y :=
        Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := c)).le
    _ = 2 ^ (c + is_scalar_tower_map 2 Y) := by rw [pow_add]
    _ ≤ 2 ^ 2 ^ (2 ^ Y + 1) := by
        apply Nat.pow_le_pow_right (by norm_num)
        rw [pow_succ, ← h2]; omega
    _ ≤ 2 ^ 2 ^ 2 ^ (Y + 1) := by
        apply Nat.pow_le_pow_right (by norm_num)
        apply Nat.pow_le_pow_right (by norm_num)
        rw [pow_succ]
        have := Nat.one_le_two_pow (n := Y)
        omega

private theorem inner_product_bound_by_4_pow (g : ℕ) :
    10 ^ 15 * ((2 * (g + 1) ^ 4 + 1) ^ 3 + 1) ^ 5 ≤ 2 * 10 ^ 22 * (g + 1) ^ 60 ∧
      2918 * (g + 12) ≤ 2 * 10 ^ 22 * (g + 1) ^ 60 ∧
      2 * (2 * g + 3) ≤ is_scalar_tower_map 2 (2 * 10 ^ 22 * (g + 1) ^ 60) ∧
      2 * 10 ^ 22 * (g + 1) ^ 60 + 1 ≤ 10 ^ 23 * (g + 1) ^ 60 := by
  have hu : 1 ≤ (g + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have h_div_le_self : g + 1 ≤ (g + 1) ^ 60 := Nat.le_self_pow (by norm_num) _
  have h1 : (2 * (g + 1) ^ 4 + 1) ^ 3 + 1 ≤ 28 * ((g + 1) ^ 4) ^ 3 := by
    have : 2 * (g + 1) ^ 4 + 1 ≤ 3 * (g + 1) ^ 4 := by omega
    have h3 := Nat.pow_le_pow_left this 3
    have : 1 ≤ ((g + 1) ^ 4) ^ 3 := Nat.one_le_pow _ _ (by omega)
    rw [mul_pow] at h3
    omega
  have h2 := Nat.pow_le_pow_left h1 5
  rw [mul_pow, ← pow_mul, ← pow_mul] at h2
  norm_num at h2
  have hY : 2 * (2 * g + 3) ≤ 2 * 10 ^ 22 * (g + 1) ^ 60 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, ?_, by nlinarith⟩
  have a1 := Nat.lt_two_pow_self (n := 2 * 10 ^ 22 * (g + 1) ^ 60)
  have a2 := Nat.lt_two_pow_self (n := 2 ^ (2 * 10 ^ 22 * (g + 1) ^ 60))
  have : is_scalar_tower_map 2 (2 * 10 ^ 22 * (g + 1) ^ 60) = 2 ^ 2 ^ (2 * 10 ^ 22 * (g + 1) ^ 60) := by
    simp [is_scalar_tower_map]
  omega

private theorem linear_combination_f3_bound {g m R e : ℕ} (hm : m ≤ g)
    (hR : R ≤ is_scalar_tower_map 3 (2 * 10 ^ 22 * (g + 1) ^ 60))
    (he : e ≤ is_scalar_tower_map 3 (2 * 10 ^ 22 * (g + 1) ^ 60) + 1) :
    2 * (m * e + (m + 2) * R) ≤ is_scalar_tower_map 3 (10 ^ 23 * (g + 1) ^ 60) := by
  obtain ⟨-, -, hc, hY⟩ := inner_product_bound_by_4_pow g
  set Y := 2 * 10 ^ 22 * (g + 1) ^ 60
  have hgt : g + 1 ≤ is_scalar_tower_map 3 Y := by
    have : is_scalar_tower_map 3 Y = 2 ^ is_scalar_tower_map 2 Y := by simp [is_scalar_tower_map]
    have := Nat.lt_two_pow_self (n := is_scalar_tower_map 2 Y)
    omega
  have h1 : 2 * (m * e + (m + 2) * R) ≤ 2 * (2 * g + 3) * is_scalar_tower_map 3 Y := by
    have := Nat.mul_le_mul hm he
    have := Nat.mul_le_mul (show m + 2 ≤ g + 2 by omega) hR
    nlinarith
  exact h1.trans ((f2_times_f3_le_f3_succ hc).trans (f_h_monotone 3 hY))

private theorem iterate_f_bound_by_f2 (h_norm_bound_6 : growth_hierarchy_axioms_number_field_approximation_and_witt_vectors) (g : ℕ) : g ≤ (tower_growth_function_number_field_approximation_and_witt_vectors (g + 1))^[9 ^ (2 + 1)] g ∧
    (tower_growth_function_number_field_approximation_and_witt_vectors (g + 1))^[9 ^ (2 + 1)] g ≤ is_scalar_tower_map 2 (2 * 10 ^ 22 * (g + 1) ^ 60) ∧
      (tower_growth_function_number_field_approximation_and_witt_vectors (g + 1))^[9 ^ (2 + 1)] ((tower_growth_function_number_field_approximation_and_witt_vectors (g + 1))^[9 ^ (2 + 1)] g) ≤
        is_scalar_tower_map 2 (2 * 10 ^ 22 * (g + 1) ^ 60) := by
  obtain ⟨h_growth_axioms, hclosed, h_closed_bound⟩ := h_norm_bound_6 (g + 1)
  obtain ⟨tower_growth_result, -⟩ := h_closed_bound (tower_growth_function_number_field_approximation_and_witt_vectors (g + 1)) h_growth_axioms
  obtain ⟨-, hWY, -, -⟩ := inner_product_bound_by_4_pow g
  have main_implication_29 : (tower_growth_function_number_field_approximation_and_witt_vectors (g + 1))^[9 ^ (2 + 1)] ((tower_growth_function_number_field_approximation_and_witt_vectors (g + 1))^[9 ^ (2 + 1)] g) ≤
      is_scalar_tower_map 2 (2 * 10 ^ 22 * (g + 1) ^ 60) := by
    rw [← Function.iterate_add_apply]
    exact (hclosed _ g).trans ((tower_bound_by_f2_scaled g).trans (f_h_monotone 2 hWY))
  have h_bound_instance := tower_growth_result 0 (9 ^ (2 + 1)) g g (Nat.zero_le _) le_rfl
  have hS2 := tower_growth_result 0 (9 ^ (2 + 1)) ((tower_growth_function_number_field_approximation_and_witt_vectors (g + 1))^[9 ^ (2 + 1)] g)
    ((tower_growth_function_number_field_approximation_and_witt_vectors (g + 1))^[9 ^ (2 + 1)] g) (Nat.zero_le _) le_rfl
  rw [Function.iterate_zero_apply] at h_bound_instance hS2
  exact ⟨h_bound_instance, hS2.trans main_implication_29, main_implication_29⟩

private theorem f2_f3_successor_chain (g : ℕ) :
    is_scalar_tower_map 2 (2 * 10 ^ 22 * (g + 1) ^ 60) + 1 ≤ is_scalar_tower_map 3 (10 ^ 23 * (g + 1) ^ 60) ∧
      is_scalar_tower_map 3 (10 ^ 15 * ((2 * (g + 1) ^ 4 + 1) ^ 3 + 1) ^ 5) + 1 ≤
        is_scalar_tower_map 3 (2 * 10 ^ 22 * (g + 1) ^ 60) + 1 ∧
      is_scalar_tower_map 3 (2 * 10 ^ 22 * (g + 1) ^ 60) + 1 ≤ is_scalar_tower_map 3 (10 ^ 23 * (g + 1) ^ 60) := by
  obtain ⟨hXY, -, -, -⟩ := inner_product_bound_by_4_pow g
  set Y := 2 * 10 ^ 22 * (g + 1) ^ 60
  have h3 : is_scalar_tower_map 3 Y = 2 ^ is_scalar_tower_map 2 Y := by simp [is_scalar_tower_map]
  have fin_succ_lt : is_scalar_tower_map 2 Y < is_scalar_tower_map 3 Y := by rw [h3]; exact Nat.lt_two_pow_self
  have h_sub_fin_bound : is_scalar_tower_map 3 Y + 1 ≤ is_scalar_tower_map 3 (10 ^ 23 * (g + 1) ^ 60) := by
    have := linear_combination_f3_bound (g := g) (m := 0) (R := is_scalar_tower_map 3 Y) (e := 0) (Nat.zero_le _) le_rfl
      (Nat.zero_le _)
    have h1 : 1 ≤ is_scalar_tower_map 3 Y := by rw [h3]; exact Nat.one_le_two_pow
    omega
  exact ⟨by omega, Nat.add_le_add_right (f_h_monotone 3 hXY) 1, h_sub_fin_bound⟩
theorem size_arithmetic_inequality (h_norm_bound_6 : growth_hierarchy_axioms_number_field_approximation_and_witt_vectors) {g m : ℕ} (hm : m ≤ g) :
    g ≤ (tower_growth_function_number_field_approximation_and_witt_vectors (g + 1))^[9 ^ (2 + 1)] g ∧
      (tower_growth_function_number_field_approximation_and_witt_vectors (g + 1))^[9 ^ (2 + 1)] ((tower_growth_function_number_field_approximation_and_witt_vectors (g + 1))^[9 ^ (2 + 1)] g) ≤ is_scalar_tower_map 3 (10 ^ 23 * (g + 1) ^ 60) ∧
      is_scalar_tower_map 3 (10 ^ 15 * ((2 * (g + 1) ^ 4 + 1) ^ 3 + 1) ^ 5) + 1 ≤ is_scalar_tower_map 3 (10 ^ 23 * (g + 1) ^ 60) ∧
      ∀ R, R ≤ 2 ^ (tower_growth_function_number_field_approximation_and_witt_vectors (g + 1))^[9 ^ (2 + 1)] g →
        2 * (m * (is_scalar_tower_map 3 (10 ^ 15 * ((2 * (g + 1) ^ 4 + 1) ^ 3 + 1) ^ 5) + 1) + (m + 2) * R) ≤
          is_scalar_tower_map 3 (10 ^ 23 * (g + 1) ^ 60) := by
  obtain ⟨h_bound_instance, quadratic_form_decomp, main_implication_29⟩ := iterate_f_bound_by_f2 h_norm_bound_6 g
  obtain ⟨h_ramsey_bound, h_k_exists_2, h_bound_48⟩ := f2_f3_successor_chain g
  refine ⟨h_bound_instance, main_implication_29.trans (by omega), h_k_exists_2.trans h_bound_48, fun R hR => linear_combination_f3_bound hm ?_ h_k_exists_2⟩
  have h3 : is_scalar_tower_map 3 (2 * 10 ^ 22 * (g + 1) ^ 60) = 2 ^ is_scalar_tower_map 2 (2 * 10 ^ 22 * (g + 1) ^ 60) := by
    simp only [is_scalar_tower_map]
  rw [h3]
  exact hR.trans (Nat.pow_le_pow_right (by norm_num) quadratic_form_decomp)

end bounded_height_framework_2.additive_point_functor.tower_growth_height_inequalities
