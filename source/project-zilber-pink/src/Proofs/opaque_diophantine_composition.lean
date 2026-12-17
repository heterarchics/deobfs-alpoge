import Proofs.minkowski_diophantine_approx

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.complex_structure_matrix.matrix_step_function_data_structure
open bounded_height_framework.algebraic_number_theory_minkowski

theorem opaque_composition_theorem_diophantine_approximation_minkowski (hE : log_polynomial_bound) (hR : existence_of_constrained_solution) (hF : solution_propagation) : main_proposal := by
  intro F _ _ q r K G H a b hr hG hH hc hb boolean_component_weight hh
  obtain ⟨j, z, s₀, n₀, M, hz⟩ := hR F q r K G H a b hr hG hH hc hb boolean_component_weight ((hE F q r H hr hH).trans hh)
  exact ⟨j, _, z, s₀, n₀, M, hF F q r K G H _ _ j z s₀ n₀ M hr hH hh hz⟩

end bounded_height_framework.algebraic_number_theory_minkowski.complex_structure_matrix.matrix_step_function_data_structure
