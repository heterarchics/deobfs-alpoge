import Proofs.reduction_valuation_bound
import Proofs.frobenius_twist_limit
import Proofs.stepped_point_degree_decomposition

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms entropy_decomposition_determinant.matrix_step_filtration_foundations

namespace pairing_normalize_second_component_2

theorem pairing_normalize_second_component {A : masking_structure} (π : A.pair_type_of_A_F) (s : A.computable_with_exp_bound) : scaled_y0 (constant_term_to_one_point (π.2 s)) = (Pair.residue_map_abbrev π s, 1) := by
  simp [constant_term_to_one_point, scaled_y0, Pair.residue_map_abbrev, WittVector.constantCoeff_apply]

end pairing_normalize_second_component_2

open pairing_normalize_second_component_2 in
theorem pairing_structure_instance : pairing_normalize_second_component_2 := by
  intro A k R H N z C π E' s h_main_bound_4 hinj hoff
  have inj : Function.Injective (fun v => embed_zmod_to_algebraic_closure (N v : ZMod π.1)) :=
    measure_minkowski_constructions.shear_update_and_product_bounds.zmod_to_algebraic_closure_injective.comp hinj
  unfold mackey_prime_characteristic
  rw [probabilistic_independence_bounds.eq_of_divisor_data_no_bound π.1 _ _ _ E' (fun v => embed_zmod_to_algebraic_closure (N v : ZMod π.1)) (fun v => by simp) (fun v => ?_)
    (fun v => ?_), pairing_normalize_second_component, E'.step_identity_on_valid_points hoff]
  · simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.valuation_eventually_max, h_main_bound_4.1 v, C.degree_shifted_map v, matrix_map_int_to_ring, embed_zmod_to_algebraic_closure, scaled_y0]
  · rw [inj.extend_apply, h_main_bound_4.2.1 v, C.approximation_step_frobenius_approximation_convergence v]

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly
