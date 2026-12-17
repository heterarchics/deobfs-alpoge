import Proofs.height_bound_conjectures

namespace bounded_height_framework_2.additive_point_functor.tower_growth_height_inequalities
open bounded_height_framework_2.algebraic_number_theory_minkowski bounded_height_framework_2.algebraic_number_theory_minkowski.approximation_teichmuller

private theorem monotone_tower_growth_height_inequalities (sl_condition : degree_function_properties) (F : Type) [Field F] [NumberField F] {B B' : ℕ}
    (h : B ≤ B') : auxiliary_bound_gaussian_theta_transformations B F ≤ auxiliary_bound_gaussian_theta_transformations B' F := by
  obtain ⟨-, hL⟩ := sl_condition F
  obtain ⟨h1, hB, hm⟩ := hL B
  obtain ⟨-, hB', -⟩ := hL B'
  rw [hB, hB']
  exact mul_le_mul (by exact_mod_cast h) (hm B' h) (by linarith) (Nat.cast_nonneg _)

private theorem lower_bound_tower_growth_height_inequalities (sl_condition : degree_function_properties) (F : Type) [Field F] [NumberField F] (B : ℕ) :
    (B : ℝ) ≤ auxiliary_bound_gaussian_theta_transformations B F := by
  obtain ⟨-, hL⟩ := sl_condition F
  obtain ⟨h1, hB, -⟩ := hL B
  rw [hB]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) h1

private theorem mul_submultiplicative (sl_condition : degree_function_properties) (F : Type) [Field F] [NumberField F] (B c : ℕ) :
    (c : ℝ) * auxiliary_bound_gaussian_theta_transformations B F ≤ auxiliary_bound_gaussian_theta_transformations (c * B) F := by
  obtain ⟨-, hL⟩ := sl_condition F
  obtain ⟨-, hB, hm⟩ := hL B
  obtain ⟨-, h_nonvanishing_6, -⟩ := hL (c * B)
  rw [hB, h_nonvanishing_6, ← mul_assoc]
  push_cast
  rcases Nat.eq_zero_or_pos c with hc | hc
  · subst hc
    simp
  · exact mul_le_mul_of_nonneg_left (hm _ (Nat.le_mul_of_pos_left B hc)) (by positivity)

theorem linear_bound_tower_growth_height_inequalities (sl_condition : degree_function_properties) (F : Type) [Field F] [NumberField F] {m R a b : ℕ}
    (h : 2 * (m * a + (m + 2) * R) ≤ b) : (m : ℝ) * auxiliary_bound_gaussian_theta_transformations a F + (m + 2) * R ≤ auxiliary_bound_gaussian_theta_transformations b F := by
  set s := m * a + (m + 2) * R
  have h1 : (m : ℝ) * auxiliary_bound_gaussian_theta_transformations a F ≤ auxiliary_bound_gaussian_theta_transformations s F :=
    (mul_submultiplicative sl_condition F a m).trans (monotone_tower_growth_height_inequalities sl_condition F (Nat.le_add_right _ _))
  have h2 : ((m : ℝ) + 2) * R ≤ auxiliary_bound_gaussian_theta_transformations s F := by
    have := lower_bound_tower_growth_height_inequalities sl_condition F ((m + 2) * R)
    push_cast at this
    exact this.trans (monotone_tower_growth_height_inequalities sl_condition F (Nat.le_add_left _ (m * a)))
  have h3 : ((2 : ℕ) : ℝ) * auxiliary_bound_gaussian_theta_transformations s F ≤ auxiliary_bound_gaussian_theta_transformations b F :=
    (mul_submultiplicative sl_condition F s 2).trans (monotone_tower_growth_height_inequalities sl_condition F h)
  push_cast at h3
  linarith

theorem nonneg_tower_growth_height_inequalities (sl_condition : degree_function_properties) (F : Type) [Field F] [NumberField F] (B : ℕ) : 0 ≤ auxiliary_bound_gaussian_theta_transformations B F :=
  (Nat.cast_nonneg B).trans (lower_bound_tower_growth_height_inequalities sl_condition F B)

end bounded_height_framework_2.additive_point_functor.tower_growth_height_inequalities
