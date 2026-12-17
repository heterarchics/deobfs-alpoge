import Proofs.lattice_conjugation_approximation
import Proofs.growth_bound_predicates_2
import Proofs.height_pseudoinverse_bounds
import Proofs.diophantine_approx_transfer_2
import Proofs.diophantine_approximation_main
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.centralizer_adjoin_approximation
open Matrix Finset almost_complex_lattice_automorphic.L
open W (integrality_conditions_main over_morphism_component_properties commutant_of_lie_element irreducibility_and_nonzero height_growth_structure Pair denominators_bounded_by theta_functoriality root_system_parameters)
open matrix_determinant_diophantine_approximation (map_int_to_rat admissible_automorphism quaternion_structure algebra_homomorphism_data map_ofReal_formula complex_matrix_linear_combination commutes_with_all_tovs good_action_structure)
open matrix_determinant_diophantine_approximation.A descent_approximation_framework descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity
open descent_approximation_framework.matroid_structure_entropy_decomposition_determinant_4 hiding M
set_option maxHeartbeats 1000000 in
theorem diophantine_approximation_from_lattice_construction (pos : antitone_cone_extension) (ld : def_descent_approximation_framework_5) : main_diophantine_approximation_statement_centralizer_adjoin_approximation := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d σ₀ cut σ₁ exp_decay_factor hc U n => .up (.search_step_with_A (j := 23) (main_result_wrapper_centralizer_adjoin_approximation pos (def_descent_approximation_framework_5.exists_witness_bounded_search_witness ld) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d σ₀ cut σ₁ exp_decay_factor hc U n)
  fun R b ⟨⟨⟨⟨s1, _⟩, _⟩, existence_bound_nat_param, iterated_ack_right_bound, _, e7_weight_finset, _⟩, _, p1, _, p2, ⟨u1, _, l, Ψ, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩, snoc_extend⟩ => main_theorem_centralizer_adjoin_approximation fast_growing_bounds_algebraic.B.bounded_pseudoinverse_matrix_approx.Q.linear_combination_of_evaluations pos (def_descent_approximation_framework_5.exists_witness_bounded_search_witness ld) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n R b snoc_extend existence_bound_nat_param
    (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.rational_polynomial_bounds.fiber_set_bounded_dependence_structure s1).1 (fun k => fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.matrix_denominator_iff.1 (iterated_ack_right_bound k)) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.matrix_denominator_iff.1 e7_weight_finset) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.matrix_denominator_iff.1 p1) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.matrix_denominator_iff.1 p2) d σ₀ cut σ₁ exp_decay_factor hc
    ⟨U, fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.matrix_denominator_iff.1 u1, Ψ, fun i j => fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.rational_polynomial_bounds.mv_poly_height_bound_mono (double_submodule_via_product i j) l, triple_product_of_t_minus_one_is_zero⟩)
end almost_complex_lattice_automorphic.centralizer_adjoin_approximation
