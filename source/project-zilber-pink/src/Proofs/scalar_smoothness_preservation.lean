import Proofs.sieve_approximation_implications

open scoped NNReal

namespace bounded_height_framework.E.structure_lt_m.polynomial_function_family.main_arithmetic_geometry_results
open entropy_decomposition_determinant bounded_height_framework.E bounded_height_framework.E.structure_lt_m

theorem unit_scalar_preserves_smoothness : unit_scalar_preserves_smoothness_and_degree := by
  intro A d y R g hF hI
  exact ⟨hF.map_submodule_by_linear g, entropy_decomposition_determinant.measure_minkowski_constructions.asymptotic_bounds_and_scaling.group_action_preserves_bounded hI g, d.degree_invariant_under_torsor g hF⟩

theorem integer_scalar_preserves_smoothness_and_bounds_degree_scalar_smoothness_preservation : integer_scalar_preserves_smoothness_and_bounds_degree_sieve_approximation_implications := by
  intro A d y R k hF hI
  refine ⟨hF.smul _, hI.smul k, le_of_eq ?_⟩
  have h := d.D_smul_eq (k : ℝ≥0) 0 y
  rw [entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.step_zero_eq_self] at h
  rw [h, NNReal.coe_natCast]

theorem implication_prop_d_instance : axioms_hypotheses_imply_unit_scalar_smoothness := fun _ _ => unit_scalar_preserves_smoothness

theorem implication_prop_e_instance : axioms_hypotheses_imply_integer_scalar_smoothness := fun _ _ => integer_scalar_preserves_smoothness_and_bounds_degree_scalar_smoothness_preservation

end bounded_height_framework.E.structure_lt_m.polynomial_function_family.main_arithmetic_geometry_results
