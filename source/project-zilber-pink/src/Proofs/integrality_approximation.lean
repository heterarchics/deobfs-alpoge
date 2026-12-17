import Proofs.bounded_field_extension
import Proofs.complexity_bound_arithmetic
import Proofs.fiber_coset_separation
import Proofs.dimension_count_kernel_bound
import Proofs.bounded_field_degree_diophantine
import Proofs.inductive_growth_conjugacy
import Proofs.bounded_complex_properties_2
import Proofs.eigenvalue_torsion_height
import Proofs.finite_order_eigenvalue_props
import Proofs.arith_frob_bound

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
namespace fast_growing_bounds_algebraic.bounded_field_degree_framework
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining fast_growing_bounds_algebraic.Y
variable [sc_extended_class]
class good_element_structure_graded_factorization_step : Prop where
  env : ∀ S, algebraic_fixed_point_property S
  property_R_monotone : ∀ S, lie_adjugation_intertwining.multivariate_polynomial_vanishing_lie_adjugation_intertwining S
  main_result_S : lie_adjugation_intertwining.diophantine_approximation_property_lie_adjugation_intertwining
  ch : E.arith_frob_bound_prop
  hd : matrix_analytic_at
  option_eval_selector : ring_hom_power_series_height_bound
  gen : bounded_extension_property_bounded_field_degree_framework
  hb : ∀ S, bounded_relation_property_p_adic_valuation_galois_2 S
  cn : inductive_growth_and_conjugacy_bounds.property_with_bound
  galois_span : inductive_growth_and_conjugacy_bounds.subgroup_construction_prop
  ce : inductive_growth_and_conjugacy_bounds.main_inductive_step_prop
namespace special_point_condition
theorem integrality_bound_from_object (o : transfer_data_structure_lie_adjugation_intertwining.linear_relation_integrality_bound) : lie_algebra_torsion_bound := fun s a => filter_add_step 9 (o s a) fun R b h => p_adic_quotient_completion.bounded_approximation_with_bound_bounded_approximation_and_integrality s R b h a
theorem galois_image_membership (o : transfer_data_structure_lie_adjugation_intertwining.rational_point_approximation_bound) : field_extension_bounded_generator := fun s => double_family 15 (o s) fun _ b h =>
  let ⟨c, a, r, d, e⟩ := algebraic_closure_coefficient_map.existive_bounded_witness_pair (algebraic_closure_coefficient_map.unique_solution_bound K.holds_free_lattice_evaluation.main_K_tensor_ranking_instance K.holds_free_lattice_evaluation.weighted_sum_sieve_parameters_and_approximation integrality_conditions_main) s b (s.hH.2.1 ▸ h); ⟨c, a, r, gl_scaling_invariance.up d, e⟩
theorem main_approximation_existence_result (_ : transfer_data_structure_lie_adjugation_intertwining.coefficient_integrality_bound) : polynomial_coefficient_height_bound_field_extension_approximation := fun d J => ⟨(2 * d + 2 * (J + 1) ^ d + 6) * ((J + 1) ^ d + 1), algebraic_closure_coefficient_map.bound_double_exponential d J⟩
theorem discriminant_approximation_from_hypothesis (_ : transfer_data_structure_lie_adjugation_intertwining.discriminant_and_approximation_bound) : number_field_integral_approximation := fun n => ⟨n * n + n + 4 + (2 * (n + 2) + 3), algebraic_closure_coefficient_map.bound_quadratic_index n⟩
theorem trace_norm_lt_one_implies_x_small (o : finite_class_number_property) : finite_order_conjugacy_property := fun n l H σ => filter_add_step 9 (o n l H σ) fun R b h => integral_dependence_proof.main_result_span_approximation_and_modular_liftability o n l H σ R b h.2.2
theorem scaled_length (property_N : expressible_by_small_shifted_circuit.unit_eigenvalue_condition) : bounded_annihilation_property := fun D => .intro (c_k_in_T D.n (∑ i, ∑ j, ∑ k, (D.L.c k i j).natAbs))
  (b := by unfold c_k_in_T c_i_in_E exponential_bound_k_bounded_field_degree_framework evaluation_dense_subset.K; infer_instance) (bounded_field_degree_framework.scaled_length property_N D fun i => Finset.single_le_sum
    (f := fun i => ∑ j, ∑ k, (D.L.c k i j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
end special_point_condition
end fast_growing_bounds_algebraic.bounded_field_degree_framework
