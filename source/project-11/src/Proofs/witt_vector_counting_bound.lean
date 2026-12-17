import Proofs.witt_vector_approximation
import Proofs.teichmuller_lift_precision

section

namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
open bounded_height_framework

private theorem counting_function_upper_bound_witt_vector_approximation_2 (N c n : ℕ) : valuation_filtration_witt_vectors.recursive_bound_sequence_witt_vector_valuation_filtration_2 N c n ≤ 2 * c * (N + 2) ^ n :=
    by
  induction n with
  | zero => simp only [valuation_filtration_witt_vectors.recursive_bound_sequence_witt_vector_valuation_filtration_2, pow_zero]; omega
  | succ n ih =>
    rw [valuation_filtration_witt_vectors.recursive_bound_sequence_witt_vector_valuation_filtration_2, pow_succ]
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

theorem teichmuller_lift_from_weighted_change : step_teichmuller_lift := by
  intro a G G' h N c n hn
  exact ⟨valuation_filtration_witt_vectors.recursive_bound_sequence_witt_vector_valuation_filtration_2 N c n, (counting_function_upper_bound_witt_vector_approximation_2 N c n).trans ((exponential_bound_by_growth_function hn).trans
    (le_G_prime h _)), valuation_filtration_witt_vectors.teichmuller_lift_precision_bound N c n⟩

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition

end
