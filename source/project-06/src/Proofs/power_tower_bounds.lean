import Proofs.diophantine_size_bounds
import Proofs.tower_power_bounds

noncomputable section
namespace bounded_height_framework.diophantine_height_bounds_3
open diophantine_approximation_height_bounds bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_roth_theorem bounded_height_framework.transcendence_degree_height_bounds.tower_function_monotonicity tower_power_bounds

namespace power_tower_bounds

variable {P a k : ℕ}

theorem power_bound_sum_exponent (hP : 1 ≤ P) {y t : ℕ} (ha : a ≤ P ^ sub_fin_succ 1 y) (hk : k ≤ sub_fin_succ 1 t) :
    a ^ k ≤ P ^ sub_fin_succ 1 (y + t) :=
  (le_pow_mul_le_pow_mul ha k).trans (Nat.pow_le_pow_right hP ((Nat.mul_le_mul_left _ hk).trans_eq (pow_add 2 y t).symm))

theorem sum_squared_bound (g : ℕ) : 10 ^ 15 ≤ threshold_power g 5 ∧ g + 1 ≤ threshold_power g 5 ∧ threshold_power g 3 ≤ threshold_power g 5 ∧ threshold_power g 4 ≤ threshold_power g 5 := by
  unfold threshold_power
  refine ⟨?_, le_trans (by omega) (Nat.le_self_pow (by norm_num) _), Nat.pow_le_pow_right (by omega) (by norm_num),
    Nat.pow_le_pow_right (by omega) (by norm_num)⟩
  calc 10 ^ 15 = 1000 ^ 5 := by norm_num
    _ ≤ (1000 * (g + 1)) ^ 5 := Nat.pow_le_pow_left (by omega) 5

theorem power_two_le_poly_tower_bound (g j : ℕ) : 2 ^ exponent_parameter g j ≤ (j + 2) ^ sub_fin_succ 1 (threshold_power g 5 + 2) := by
  have hl : 2 ^ Nat.log 2 (j + 1) ≤ j + 1 := Nat.pow_log_le_self 2 (by omega)
  have linear_le_tower : 2 ^ (Nat.log 2 (j + 1) + 1) ≤ (j + 2) ^ 2 := by
    rw [pow_succ]
    nlinarith
  rw [exponent_parameter, pow_add]
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left (show 2 ≤ j + 2 by omega) _) linear_le_tower).trans ?_
  rw [← pow_add]
  refine Nat.pow_le_pow_right (by omega) ?_
  change 2 ^ threshold_power g 5 + 2 ≤ 2 ^ (threshold_power g 5 + 2)
  have h1 := Nat.one_le_two_pow (n := threshold_power g 5)
  have e : 2 ^ (threshold_power g 5 + 2) = 2 ^ threshold_power g 5 * 4 := by rw [pow_add]; norm_num
  omega

end power_tower_bounds

open power_tower_bounds in
theorem main_result_32 : diophantine_height_bounds_3.power_tower_bounds := by
  intro hF g j
  obtain ⟨h_pow_le_3, hg, h3, h4⟩ := sum_squared_bound g
  have hP : 2 ≤ j + 2 := by omega
  have hB := power_two_le_poly_tower_bound g j
  have hG := (hF 0).2.1 9 (2 ^ exponent_parameter g j)
  have hE : (0 + 11) ^ (2 * 9) ≤ sub_fin_succ 1 64 := by
    change _ ≤ 2 ^ 64
    norm_num
  have e2 : 2 * 10 ^ 15 * (g + 1) ^ 5 = 2 * threshold_power g 5 := by
    unfold threshold_power
    ring
  rw [final_bound_with_factorial, tower_degree_parameter, e2, nested_power_index]
  generalize 2 ^ exponent_parameter g j = B at hB hG ⊢
  generalize (0 + 11) ^ (2 * 9) = E at hE hG
  generalize (four_distinct_indices.tower_growth_function_number_field_approximation_and_witt_vectors 0)^[9] B = F at hG ⊢
  generalize threshold_power g 3 = matrix_divisibility_implies_subspace_preservation at h3 ⊢
  generalize threshold_power g 4 = four_element_fin_vector at h4 ⊢
  generalize threshold_power g 5 = W at h_pow_le_3 hg h3 h4 hB ⊢
  have hT : ∀ {c : ℕ}, c ≤ W → c ≤ (j + 2) ^ sub_fin_succ 1 W := fun h => tower_bound_implies_power_bound hP (tower_le_implies_le_of_le h)
  have inv_decomp_hypotheses : 2 ≤ W := by linarith
  have h1 : 0 + B + 2 ≤ (j + 2) ^ sub_fin_succ 1 (W + 3) := by
    rw [Nat.zero_add]
    exact tower_sum_bound (h := 0) hP hB (hT inv_decomp_hypotheses) (by omega) (by omega)
  have h2 : F ≤ (j + 2) ^ sub_fin_succ 1 (W + 3 + 64) := hG.trans (power_bound_sum_exponent (by omega) h1 hE)
  have h_g3_fixed : B * F ≤ (j + 2) ^ sub_fin_succ 1 (W + 68) := tower_product_bound_tower_power_bounds (h := 0) hP hB h2 (by omega) (by omega)
  have h_a4_ne_zero : 1 + B * F ≤ (j + 2) ^ sub_fin_succ 1 (W + 69) :=
    tower_sum_bound (h := 0) hP (hT (by omega)) h_g3_fixed (by omega) (by omega)
  have h5 : B * (1 + B * F) ≤ (j + 2) ^ sub_fin_succ 1 (W + 70) := tower_product_bound_tower_power_bounds (h := 0) hP hB h_a4_ne_zero (by omega) (by omega)
  have reduction_coordinate_height_dichotomy : g + B * (1 + B * F) ≤ (j + 2) ^ sub_fin_succ 1 (W + 71) :=
    tower_sum_bound (h := 0) hP (hT (by omega)) h5 (by omega) (by omega)
  have h7 : g + B * (1 + B * F) + 1 ≤ (j + 2) ^ sub_fin_succ 1 (W + 72) :=
    tower_sum_bound (h := 0) hP reduction_coordinate_height_dichotomy (hT (by omega)) (by omega) (by omega)
  have z_sub_x_ne_zero : (g + B * (1 + B * F) + 1) ^ 5 ≤ (j + 2) ^ sub_fin_succ 1 (W + 72 + 3) :=
    power_bound_sum_exponent (by omega) h7 (by change 5 ≤ 2 ^ 3; norm_num)
  have hA : 10 ^ 15 * (g + B * (1 + B * F) + 1) ^ 5 ≤ (j + 2) ^ sub_fin_succ 1 (W + 76) :=
    tower_product_bound_tower_power_bounds (h := 0) hP (hT h_pow_le_3) z_sub_x_ne_zero (by omega) (by omega)
  generalize 10 ^ 15 * (g + B * (1 + B * F) + 1) ^ 5 = A at hA ⊢
  have h_c_sq_bound : 2 ^ four_element_fin_vector ≤ (j + 2) ^ sub_fin_succ 1 W := two_pow_tower_bound hP (tower_le_implies_le_of_le h4)
  have hM : matrix_divisibility_implies_subspace_preservation + 2 ^ four_element_fin_vector + 1 + 1 ≤ (j + 2) ^ sub_fin_succ 1 (W + 3) :=
    tower_sum_bound (h := 0) (z := W + 3) hP
      (tower_sum_bound (h := 0) (z := W + 2) hP (tower_sum_bound (h := 0) (z := W + 1) hP (hT h3) h_c_sq_bound
        (by omega) (by omega)) (hT (by omega)) (by omega) (by omega)) (hT (by omega)) (by omega) (by omega)
  have hs : A + (matrix_divisibility_implies_subspace_preservation + 2 ^ four_element_fin_vector + 1 + 1) + 1 ≤ (j + 2) ^ sub_fin_succ 1 (W + 78) :=
    tower_sum_bound (h := 0) hP (tower_sum_bound (h := 0) (z := W + 77) hP hA hM (by omega) (by omega))
      (hT (by omega)) (by omega) (by omega)
  have h_w_prime_times_w : sub_fin_succ 1 (W + 78) ≤ 2 ^ (2 * W) := Nat.pow_le_pow_right (n := 2) (by norm_num) (show W + 78 ≤ 2 * W by linarith)
  have bounded_rational_projection_from_linear_map : sub_fin_succ 4 four_element_fin_vector = sub_fin_succ 3 (2 ^ four_element_fin_vector) := (tower_composition_tower_function_monotonicity 1 four_element_fin_vector 3).symm
  calc sub_fin_succ 3 A + (sub_fin_succ 3 matrix_divisibility_implies_subspace_preservation + sub_fin_succ 4 four_element_fin_vector + 1) ≤ sub_fin_succ 3 A + sub_fin_succ 3 (matrix_divisibility_implies_subspace_preservation + 2 ^ four_element_fin_vector + 1 + 1) := by
        rw [bounded_rational_projection_from_linear_map]
        exact Nat.add_le_add_left (tower_succ_bound_add (tower_sum_subadditivity 2 matrix_divisibility_implies_subspace_preservation (2 ^ four_element_fin_vector)) le_rfl) _
    _ ≤ sub_fin_succ 3 (A + (matrix_divisibility_implies_subspace_preservation + 2 ^ four_element_fin_vector + 1 + 1) + 1) := tower_sum_subadditivity 2 _ _
    _ ≤ _ := tower_monotone_right 3 (hs.trans (Nat.pow_le_pow_right (by omega) h_w_prime_times_w))

end bounded_height_framework.diophantine_height_bounds_3
