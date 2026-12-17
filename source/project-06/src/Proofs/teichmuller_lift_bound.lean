module

public import Proofs.rational_function_persistence
public import Proofs.teichmuller_lift_bounds

@[expose] public section

namespace bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization

private theorem bound_on_number_field_approximation_and_witt_vectors (N c n : ℕ) : absolute_value_bound_for_integral_element N c n ≤ 2 * c * (N + 2) ^ n := by
  induction n with
  | zero => simp only [absolute_value_bound_for_integral_element, pow_zero]; omega
  | succ n ih =>
    rw [absolute_value_bound_for_integral_element, pow_succ]
    nlinarith [Nat.mul_le_mul_left (N + 1) ih,
      Nat.le_mul_of_pos_right (2 * c) (show 0 < (N + 2) ^ n by positivity)]

private theorem exponential_bound_by_growth_function {a N c n : ℕ} (hn : n ≤ a) :
    2 * c * (N + 2) ^ n ≤ tower_growth_function_number_field_approximation_and_witt_vectors a (N + c) := by
  set B := a + (N + c) + 2 with hB
  have h1 : 1 ≤ B := by omega
  have h2 : 2 * c ≤ B ^ 2 := by nlinarith
  have h3 : (N + 2) ^ n ≤ B ^ a :=
    (Nat.pow_le_pow_left (by omega) n).trans (Nat.pow_le_pow_right h1 hn)
  have h4 : 2 + a ≤ (a + 10) ^ 2 := by nlinarith
  calc 2 * c * (N + 2) ^ n ≤ B ^ 2 * B ^ a := Nat.mul_le_mul h2 h3
    _ = B ^ (2 + a) := (pow_add B 2 a).symm
    _ ≤ B ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right h1 h4
    _ = tower_growth_function_number_field_approximation_and_witt_vectors a (N + c) := rfl

private theorem le_G_prime {a : ℕ} {G G' : ℕ → ℕ} (h : field_lifting_and_implicit_function a G G') (b : ℕ) :
    tower_growth_function_number_field_approximation_and_witt_vectors a b ≤ G' b := by
  obtain ⟨⟨hmono, h_growth_axioms⟩, is_match_at⟩ := h
  have fiber_product_construction : id ≤ G := fun x =>
    ((show x ≤ a + x + 2 by omega).trans (Nat.le_self_pow (by positivity) _)).trans (h_growth_axioms x)
  have z_sub_x_ne_zero : b ≤ G^[8] b := Function.id_le_iterate_of_id_le fiber_product_construction 8 b
  calc tower_growth_function_number_field_approximation_and_witt_vectors a b ≤ G b := h_growth_axioms b
    _ ≤ G (G^[8] b) := hmono z_sub_x_ne_zero
    _ = G^[9] b := (Function.iterate_succ_apply' G 8 b).symm
    _ ≤ G' b := is_match_at b

theorem main_result_step_teichmuller_lift : step_teichmuller_lift := by
  intro a G G' h N c n hn
  exact ⟨absolute_value_bound_for_integral_element N c n, (bound_on_number_field_approximation_and_witt_vectors N c n).trans ((exponential_bound_by_growth_function hn).trans
    (le_G_prime h _)), bounded_height_framework.height_bound_implications.Loc.field_extension_data.teichmuller_lift_bound_exists witt_vector_ideal_instance N c n⟩

end bounded_height_framework.V.four_distinct_indices

end
