import Proofs.adelic_height_polynomial

namespace ideal_saturation_main_theorems.K

structure full_local_data_structure : Prop where
  loc : modular_action_structure
  weighted_det_axioms : weighted_determinant_axioms
  bounded_invariant : modular_action_structure → height_function_existence_with_finiteness
  height_strict_increase : height_strict_increase_property
  extend : modular_action_structure → height_function_existence_with_finiteness → height_strict_increase_property → main_implication_framework
  exists_near_neighbor_subset : convex_combination_variance_bound
  supremum_bound : weighted_determinant_axioms → convex_combination_variance_bound → matrix_degree_bound_with_field_embedding
  matrix_valuation_factorization : covering_interval_codimension_generators
  valuation_bound_11 : weighted_determinant_axioms → covering_interval_codimension_generators → valuation_bound_on_leading_term
  valuation_framework : factorial_pairing_symmetry_and_nonvanishing_derivation_valuation_framework_3
  invariant : weighted_determinant_axioms → valuation_bound_on_leading_term → factorial_pairing_symmetry_and_nonvanishing_derivation_valuation_framework_3 → equivariance_preserving
  h_height_bound : modular_action_structure → weighted_determinant_axioms → height_function_existence_with_finiteness → height_bound_via_homogeneous_polynomial
  tensor : weighted_determinant_axioms → main_implication_framework → matrix_degree_bound_with_field_embedding → equivariance_preserving → height_bound_via_homogeneous_polynomial → adelic_height_bounds
  split : modular_action_structure → height_function_existence_with_finiteness → height_strict_increase_property → matrix_split_data

structure reduced_local_data_structure : Prop where
  loc : modular_action_structure
  weighted_det_axioms : weighted_determinant_axioms
  bounded_invariant : height_function_existence_with_finiteness
  tensor : adelic_height_bounds
  split : matrix_split_data

theorem full_implies_reduced_local_data (q : full_local_data_structure) : reduced_local_data_structure :=
  have h_integrality_bounds := q.loc
  have h_q_field := q.weighted_det_axioms
  have q_4 := q.bounded_invariant h_integrality_bounds
  have h_q_8 := q.height_strict_increase
  have h_extend_2 := q.extend h_integrality_bounds q_4 h_q_8
  have h_near_neighbor := q.exists_near_neighbor_subset
  have h_sup_bound_3 := q.supremum_bound h_q_field h_near_neighbor
  have h_matrix_val_factor := q.matrix_valuation_factorization
  have h_q_apply_3 := q.valuation_bound_11 h_q_field h_matrix_val_factor
  have h_q_field_2 := q.valuation_framework
  have h_invariant := q.invariant h_q_field h_q_apply_3 h_q_field_2
  have h_q_result_2 := q.h_height_bound h_integrality_bounds h_q_field q_4
  have h_tensor := q.tensor h_q_field h_extend_2 h_sup_bound_3 h_invariant h_q_result_2
  have h_intro_var_2 := q.split h_integrality_bounds q_4 h_q_8
  ⟨h_integrality_bounds, h_q_field, q_4, h_tensor, h_intro_var_2⟩

end ideal_saturation_main_theorems.K
