import Proofs.growth_function_iteration
import Proofs.transcendence_degree_bounds_8

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.basis_existence_decomposition
open fast_growing_bounds_algebraic.tower_exp_and_integral_bounds
variable {F G : Sc}
theorem linear_combination_of_evaluations (h : ∀ R, A 9 R ≤ F R) : bounded_coefficient_growth F := fun _ _ _ _ _ _ _ => kernel_sub.vanishing_of_matrix_power h
theorem zmod_multiplication_identity (h : separable_property F G) : lie_bound_existence G := fun R σ _ _ b c => ⟨fun _ _ p u s => vector_weight_support.mono ((tower_index_monotone (by omega) R).trans (h.a_9_le_g_r R)) (kernel_sub.common_zero_transcendence_degree b c p u s),
  fun _ _ _ m x0 e => denominator_monotone (kernel_sub.span_covers_top b c m x0 e) ((fast_growing_bounds_algebraic.K.infl_bound_via_A h.1 (by omega) R).trans (h.iterate_le_g_r R 5))⟩
end fast_growing_bounds_algebraic.basis_existence_decomposition
