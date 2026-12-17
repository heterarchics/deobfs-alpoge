import Proofs.reduction_valuation_bound
import Proofs.zeta_frobenius_convergence
import Proofs.step_projection_volume

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms entropy_decomposition_determinant.matrix_step_filtration_foundations

namespace pairing_normalize_second_component_2

theorem pairing_normalize_second_component {A : masking_structure} (π : A.e7_structure) (s : A.main_hypotheses_bundle_automorphic_transfer_framework_2) : scaled_y0 (constant_term_to_one_point (π.2 s)) = (Pair.lift_zmod_equidistribution_approximation π s, 1) := by
  simp [constant_term_to_one_point, scaled_y0, Pair.lift_zmod_equidistribution_approximation, WittVector.constantCoeff_apply]

end pairing_normalize_second_component_2

open pairing_normalize_second_component_2 in
theorem pairing_structure_instance : pairing_normalize_second_component_2 := by
  intro A k R H N z C π E' s h_main_bound_2 hinj hoff
  have inj : Function.Injective (fun v => embed_zmod_to_algebraic_closure (N v : ZMod π.1)) :=
    measure_minkowski_constructions.shear_update_and_product_bounds.zmod_unit_injective.comp hinj
  unfold mackey_prime_characteristic
  rw [probabilistic_independence_bounds.zeta_equals_divisor_eval_general π.1 _ _ _ E' (fun v => embed_zmod_to_algebraic_closure (N v : ZMod π.1)) (fun v => by simp) (fun v => ?_)
    (fun v => ?_), pairing_normalize_second_component, E'.step_id_on_valid hoff]
  · simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_combination_of_evaluations, h_main_bound_2.1 v, C.parameterized_level_map v, matrix_map_int_to_ring, embed_zmod_to_algebraic_closure, scaled_y0]
  · rw [inj.extend_apply, h_main_bound_2.2.1 v, C.scaled_ker_projection v]

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly
