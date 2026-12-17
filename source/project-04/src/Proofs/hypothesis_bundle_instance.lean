import Proofs.finite_place_valuation_bounds
import Proofs.place_valuation_weight_bounds
import Proofs.lipschitz_weight_bound
import Proofs.height_null_vector_main
import Proofs.box_space_evaluation
import Proofs.generic_fiber_splits
import Proofs.matrix_determinant_height
import Proofs.place_separation_density
import Proofs.mobius_height_bounds
import Proofs.hypotheses_implication_chain
import Proofs.galois_height_bound
import Proofs.rational_projection_bounds
import Proofs.splitting_roots_implication
import Proofs.bootstrap_trace_bounds
import Proofs.iterative_closure_stabilization
import Proofs.nonzero_weight_chain
import Proofs.valuation_place_bounds
import Proofs.diophantine_approximation_contradiction
import Proofs.valuation_approximation_chain
import Proofs.bilinear_vanishing_swap
import Proofs.resultant_ring_homomorphism

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_comparison_framework.compatible_valuation_family_structure

theorem anonymous_instance_construction : master_hypotheses_bundle_main_implication_chains where
  p1 := P.place_valuation_bound_proposition
  p2 _ := P.galois_height_sum_bound_consequence
  two_pow_le_ack_three := P.place_distance_properties_consequence
  gauss_to_place_weight _ := P.place_weight_properties_consequence
  place_weight_sym := P.place_weight_symmetry_consequence
  term_suyput _ _ := P.place_cokernel_vanishes_consequence
  primrec2_const_second := P.distinct_embeddings_condition_holds
  prime_bound _ := P.final_result_finite_place_valuation_bounds_2
  power_eight_le_two_pow := P.discriminant_bound_from_embedding_hypotheses
  x1 := X.matrix_subunitary_factorization_valuation_height_main
  C0prime_lower_bound _ := X.matrix_log_ratio_bound_valuation_height_main
  n0_cubed_le_n := X.place_wise_matrix_height_bound_valuation_height_main
  delta_le_v0_times_2T _ := X.submodule_log_ratio_bound_matrix_determinant_height_bounds
  galois_height_bound_chain := galois_height_bound_chain
  box_properties_2 := C.box_properties_main_result
  box_to_fiber _ := C.fiber_nonvanishing_and_roots_property
  box_to_grid_vanish _ := C.grid_vanishing_and_interpolation_property
  box_implies_tensor_span _ := C.tensor_product_span_property
  c1 _ := C.mod3_specialization_unconditional_height_comparison_framework
  c2 _ _ _ := C.eigenvalue_invariance_of_set_property
  matrix_divisibility_implies_subspace_preservation _ _ := C.subspace_relation_preservation_property
  four_element_fin_vector := C.small_height_null_vector_main
  shifted_cl_index _ _ _ _ := C.restricted_subgroup_degree_bound_result
  main_result_101 _ := C.rational_substitution_lift_main
  main_classification_result _ := C.factorization_and_bad_fiber_bound_main
  secondary_classification_result _ _ _ := C.generic_fiber_splits_instance
  weight_bound_via_dp_holds _ _ := C.C_property_holds
  s1 := Q_a_le_J
  s2 := bound_qa_le_j_negation_vector_bounds_3
  main_theorem_chain_2_main_implication_chains := main_theorem_chain_2_main_implication_chains
  main_theorem_chain_3_main_implication_chains := main_theorem_chain_3_main_implication_chains
  dense_pair_existence_in_finite_set := dense_pair_existence_in_finite_set
  hypotheses_implication_chain := hypotheses_implication_chain
  e1 := derivative_poly_from_coeffs
  e2 := e2
  eval_rename_sum_inr_eq_aeval_map := eval_rename_sum_inr_eq_aeval_map
  bounded_rational_projection_with_lifting_main_implication_chains := bounded_rational_projection_with_lifting_main_implication_chains
  main_implication_chain_main_implication_chains_2 := main_implication_chain_main_implication_chains_2
  nonzero_weight_existence_main_implication_chains_2 := nonzero_weight_existence_main_implication_chains_2
  valuation_decrease_under_map_main_implication_chains_3 := valuation_decrease_under_map_main_implication_chains_3
  relation_counting_bound_main_implication_chains_3 := relation_counting_bound_main_implication_chains_3
  poly_q_implies_log_height_inequality := poly_q_implies_log_height_inequality
  sum_log_place_bound_main_implication_chains_3 := sum_log_place_bound_main_implication_chains_3
  valuation_and_height_implication_chain := valuation_and_height_implication_chain
  opaque_ten_hypothesis_implication_chain := opaque_ten_hypothesis_implication_chain
  bilinear_vanishing_main_implication := bilinear_vanishing_main_implication
  base_flat_property_holds := base_flat_property_holds
  key := def_reindex_slice

end height_comparison_framework.compatible_valuation_family_structure
