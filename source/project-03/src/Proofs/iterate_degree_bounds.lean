module
public import Proofs.bounded_kernel_lift_degree
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

namespace bounded_height_framework.bounded_integral_presentation
open bounded_height_framework.V.algebraic_independence_bounding

variable {G : ℕ → ℕ}

theorem ten_cubed_le_iterate_four (h : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : 10 * (b + 1) ^ 3 ≤ G^[4] b := by
  have h₁ : b + 1 ≤ G^[2] b := h.up (i := 1) (by simpa using h.lower_tail_sup b) (by norm_num)
  have h₂ : 3 ≤ G^[2] b := le_trans (by norm_num) (h.thousand_le_double_iterate b)
  have h₃ : 10 ≤ G^[3] b := h.up (le_trans (by norm_num) (h.thousand_le_double_iterate b)) (by norm_num)
  exact h.dual_scalar_mul_le h₃ (h.two_pow_q_le_C h₁ h₂)

theorem le_iterate_five_n (h : good_function_structure_probabilistic_independence_bounds G) (n g : ℕ) : total_degree_bound_gaussian_theta_transformations_2 n g ≤ G^[5 * n] g := by
  induction n generalizing g with
  | zero => simp [total_degree_bound_gaussian_theta_transformations_2]
  | succ n ih =>
    have hs : total_degree_bound_gaussian_theta_transformations_2 n (10 * (g + 1) ^ 3) + 10 * (g + 1) ^ 3 ≤ G^[5 * n + 1] (10 * (g + 1) ^ 3) :=
      h.norm_add_le_of_le_padic_norm_bounds_and_embeddings (ih _) (h.le_iterate_self _ _)
    exact h.up (hs.trans (h.iterate_apply_le_iterate_add_fast_growing_iterate_bounds_2 (5 * n + 1) (ten_cubed_le_iterate_four h g))) (by omega)

theorem forall_lift_implies_property_result : level_relation_implies_bound_monotonicity := by
  intro G G' left_kernel_of_one_minus_eps n g hn
  have h := left_kernel_of_one_minus_eps.1
  have h₅ : 5 * g ≤ G^[99] g :=
    h.up (h.dual_scalar_mul_le (i := 2) (le_trans (by norm_num) (h.thousand_le_double_iterate g)) (h.le_iterate_self 2 g)) (by norm_num)
  calc total_degree_bound_gaussian_theta_transformations_2 n g ≤ G^[5 * n] g := le_iterate_five_n h n g
    _ ≤ G^[5 * g] g := h.lift_iterate_monotone (by omega) le_rfl
    _ ≤ iterated_99_composition G g := h.iterate_le_bounded_iterate h₅
    _ ≤ G' g := by simpa using left_kernel_of_one_minus_eps.2 g

end bounded_height_framework.bounded_integral_presentation
