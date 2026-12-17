import Proofs.height_bound_conjectures

noncomputable section
namespace bounded_height_framework_2.additive_point_functor.theta_kernel_operator_norm
open bounded_height_framework_2.algebraic_number_theory_minkowski bounded_height_framework_2.algebraic_number_theory_minkowski.approximation_teichmuller
open diophantine_approximation_height_bounds (is_scalar_tower_map)

private theorem iterated_exp_succ_unfold (h x : ℕ) : is_scalar_tower_map (h + 1) x = 2 ^ is_scalar_tower_map h x := rfl

private theorem f_h_monotone : ∀ h : ℕ, Monotone (is_scalar_tower_map h)
  | 0 => fun _ _ hab => hab
  | h + 1 => fun a b hab => by
    rw [iterated_exp_succ_unfold, iterated_exp_succ_unfold]
    exact Nat.pow_le_pow_right (by norm_num) (f_h_monotone h hab)

private theorem n_le_opaque_fn : ∀ h x : ℕ, x ≤ is_scalar_tower_map h x
  | 0, _ => le_rfl
  | h + 1, x => by
    rw [iterated_exp_succ_unfold]
    exact (n_le_opaque_fn h x).trans (Nat.lt_two_pow_self).le

private theorem tower_three_growth_inequality {x : ℕ} (hx : 1 ≤ x) : 4 * (is_scalar_tower_map 3 x + 1) ≤ is_scalar_tower_map 3 (x + 1) := by
  have h3 : is_scalar_tower_map 3 (x + 1) = 2 ^ (is_scalar_tower_map 2 x) ^ 2 := by
    show 2 ^ 2 ^ 2 ^ (x + 1) = 2 ^ (2 ^ 2 ^ x) ^ 2
    rw [pow_succ 2 x, pow_mul]
  have h2 : is_scalar_tower_map 3 x = 2 ^ is_scalar_tower_map 2 x := rfl
  have hx2 : 2 ≤ 2 ^ x := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ x := Nat.pow_le_pow_right (by norm_num) hx
  have hT : 4 ≤ is_scalar_tower_map 2 x := by
    show 4 ≤ 2 ^ 2 ^ x
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ 2 ^ x := Nat.pow_le_pow_right (by norm_num) hx2
  have hsq : is_scalar_tower_map 2 x + 3 ≤ is_scalar_tower_map 2 x ^ 2 := by nlinarith
  have house_pow_le_pow_house : 2 ^ (is_scalar_tower_map 2 x + 3) ≤ 2 ^ is_scalar_tower_map 2 x ^ 2 := Nat.pow_le_pow_right (by norm_num) hsq
  have h1 : 1 ≤ 2 ^ is_scalar_tower_map 2 x := Nat.one_le_two_pow
  rw [pow_add] at house_pow_le_pow_house
  rw [h3, h2]
  norm_num at house_pow_le_pow_house
  linarith

private theorem cubic_polynomial_bound_unimodular_matrix_tower_bounds {u v : ℕ} (h : u ≤ 5 * v) (ratio_le_sum_cross : 1 ≤ v) : u ^ 3 + 1 ≤ 126 * v ^ 3 := by
  have h1 : u ^ 3 ≤ (5 * v) ^ 3 := Nat.pow_le_pow_left h 3
  have h2 : 1 ≤ v ^ 3 := Nat.one_le_pow _ _ ratio_le_sum_cross
  nlinarith

private theorem power_bound_composition_unimodular_matrix_tower_bounds {p q : ℕ} (h : p ≤ 126 ^ 5 * q) (hq : 1 ≤ q) :
    10 ^ 15 * p + 1 ≤ 10 ^ 26 * q := by
  nlinarith

private theorem tower_polynomial_upper_bound (g : ℕ) :
    10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5 + 1 ≤ 10 ^ 26 * (g + 1) ^ 30 := by
  have ratio_le_sum_cross : 1 ≤ (g + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have ha : (g + 2) ^ 2 + 1 ≤ 5 * (g + 1) ^ 2 := by nlinarith
  have hb := cubic_polynomial_bound_unimodular_matrix_tower_bounds ha ratio_le_sum_cross
  have hc : (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5 ≤ 126 ^ 5 * (g + 1) ^ 30 := by
    calc (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5 ≤ (126 * ((g + 1) ^ 2) ^ 3) ^ 5 := Nat.pow_le_pow_left hb 5
      _ = 126 ^ 5 * (g + 1) ^ 30 := by rw [mul_pow, ← pow_mul, ← pow_mul]
  exact power_bound_composition_unimodular_matrix_tower_bounds hc (Nat.one_le_pow _ _ (by omega))

private theorem tower_polynomial_lower_bound (g : ℕ) : g ≤ 10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5 := by
  calc g ≤ (g + 2) ^ 2 + 1 := by nlinarith
    _ ≤ ((g + 2) ^ 2 + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    _ ≤ ((g + 2) ^ 2 + 1) ^ 3 + 1 := Nat.le_succ _
    _ ≤ (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5 := Nat.le_self_pow (by norm_num) _
    _ ≤ 10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5 := Nat.le_mul_of_pos_left _ (by norm_num)

theorem four_times_f_cubic_plus_one_le_f_pow_thirty (g : ℕ) :
    4 * (is_scalar_tower_map 3 (10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5) + 1) ≤ is_scalar_tower_map 3 (10 ^ 26 * (g + 1) ^ 30) := by
  have hx : 1 ≤ 10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5 := by
    have : 0 < 10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5 := by positivity
    exact this
  exact (tower_three_growth_inequality hx).trans (f_h_monotone 3 (tower_polynomial_upper_bound g))

private theorem degree_function_is_monotone_and_submultiplicative (hS : degree_function_properties) (F : Type) [Field F] [NumberField F] :
    (∀ B : ℕ, (B : ℝ) ≤ auxiliary_bound_gaussian_theta_transformations B F) ∧ (∀ B B' : ℕ, B ≤ B' → auxiliary_bound_gaussian_theta_transformations B F ≤ auxiliary_bound_gaussian_theta_transformations B' F) ∧
      ∀ B : ℕ, 4 * auxiliary_bound_gaussian_theta_transformations B F ≤ auxiliary_bound_gaussian_theta_transformations (4 * B) F := by
  obtain ⟨-, hL⟩ := hS F
  refine ⟨fun B => ?_, fun B B' hB => ?_, fun B => ?_⟩
  · obtain ⟨h1, h2, -⟩ := hL B
    rw [h2]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) h1
  · obtain ⟨h1, h2, h3⟩ := hL B
    obtain ⟨-, h2', -⟩ := hL B'
    rw [h2, h2']
    exact mul_le_mul (by exact_mod_cast hB) (h3 B' hB) (by linarith) (Nat.cast_nonneg _)
  · obtain ⟨-, h2, h3⟩ := hL B
    obtain ⟨-, h2', -⟩ := hL (4 * B)
    rw [h2, h2']
    push_cast
    have := mul_le_mul_of_nonneg_left (h3 (4 * B) (by omega)) (by positivity : (0 : ℝ) ≤ 4 * B)
    linarith

private theorem log_plus_two_v_c_le_v_C (hS : degree_function_properties) {n c C : ℕ} (hc : n + 1 ≤ c) (hC : 4 * c ≤ C) (F : Type)
    [Field F] [NumberField F] : 2 * Real.log (n + 1) + 2 * auxiliary_bound_gaussian_theta_transformations c F ≤ auxiliary_bound_gaussian_theta_transformations C F := by
  obtain ⟨homogeneous_component_id, hmono, hmul⟩ := degree_function_is_monotone_and_submultiplicative hS F
  have nonvanishing_log_representation : Real.log (n + 1) ≤ n + 1 :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have h1 : ((n : ℝ) + 1) ≤ c := by exact_mod_cast hc
  have h2 := homogeneous_component_id c
  have h3 := hmul c
  have h4 := hmono _ _ hC
  linarith

theorem log_plus_two_v_le_v_of_le_g (hS : degree_function_properties) {g n : ℕ} (hn : n ≤ g) (F : Type) [Field F]
    [NumberField F] :
    2 * Real.log (n + 1) + 2 * auxiliary_bound_gaussian_theta_transformations (is_scalar_tower_map 3 (10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5) + 1) F ≤
      auxiliary_bound_gaussian_theta_transformations (is_scalar_tower_map 3 (10 ^ 26 * (g + 1) ^ 30)) F :=
  log_plus_two_v_c_le_v_C hS (Nat.add_le_add_right (hn.trans ((tower_polynomial_lower_bound g).trans (n_le_opaque_fn 3 _))) 1)
    (four_times_f_cubic_plus_one_le_f_pow_thirty g) F

end bounded_height_framework_2.additive_point_functor.theta_kernel_operator_norm
