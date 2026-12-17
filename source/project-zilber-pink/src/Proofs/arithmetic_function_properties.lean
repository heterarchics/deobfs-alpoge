import Proofs.evaluation_extension_spectra
import Proofs.spectrum_gap_extension

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.algebraic_group_decomposition
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.algebraic_group_decomposition
structure uniform_filtration_lift_structure (F : ℕ → ℕ) : Prop where
  teichm_ller_lift : state_type_bounded_approximation_arrays F jet_uniqueness_up_to_twist rfl
  rel : state_type_bounded_approximation_arrays F definable_lattice_transfer rfl
  sc : state_type_bounded_approximation_arrays F linear_recurrence_and_polynomial_bounds rfl
  tower_one_lower_bound : state_type_bounded_approximation_arrays F prime_field_extension rfl
  aut : state_type_bounded_approximation_arrays F structural_axioms rfl
  double_unipotent_decomposition : state_type_bounded_approximation_arrays F Weyl_group_bounded_transversal rfl
  Iwasawa_decomposition : state_type_bounded_approximation_arrays F valuation_ring_Iwasawa_decomposition rfl
  lb : state_type_bounded_approximation_arrays F conjugation_integrality rfl
  eval_shift_hom : state_type_bounded_approximation_arrays F all_subsets_satisfy_property rfl
  countable_submodule_fin_direct_sum : state_type_bounded_approximation_arrays F differential_order.p_adic_group_card_bound rfl
  finsupp_of_tuple : state_type_bounded_approximation_arrays F property_with_bound rfl
  dim4_case6_evaluation_extension_holds : state_type_bounded_approximation_arrays F bounded_root_element_factorization rfl
  congruence_lift_step : state_type_bounded_approximation_arrays F realization_and_frame_condition rfl
  fact : state_type_bounded_approximation_arrays F diophantine_valuation_approximation.factorization_via_weight_shift rfl
  measure_polynomial_expansion : state_type_bounded_approximation_arrays F diophantine_valuation_approximation.local_matrix_polynomial_property rfl
  reg : state_type_bounded_approximation_arrays F ring_closure_property rfl
  at_5 : state_type_bounded_approximation_arrays F separable_element rfl
  inv : state_type_bounded_approximation_arrays F product_in_number_field rfl
  to_witness : state_type_bounded_approximation_arrays F primitive_root_conjugation rfl
  lang : state_type_bounded_approximation_arrays F frobenius_twist_conjugation rfl
  nil : state_type_bounded_approximation_arrays F diagonalization_by_weight_action_algebraic_group_decomposition_3 rfl
theorem multilinear_component_sum {F : ℕ → ℕ} (g : fast_growing_structure F) : uniform_filtration_lift_structure F :=
  ⟨teichm_ller_lift.to g, rel.to g, scaled_matrix.to g, tower_one_lower_bound.to g, gamma_in_level3_implies_L_property.to g, double_unipotent_decomposition.to g, Iwasawa_decomposition.to g, slice_u.to g, eval_shift_hom.to g, countable_submodule_fin_direct_sum.to g, finsupp_of_tuple.to g, dim4_case6_evaluation_extension_holds.to g, congruence_lift_step.to g, le_factorial.to g,
    measure_polynomial_expansion.to g, at_4.to g, at_5.to g, action_preserves_membership.to g, to_witness.to g, valuation_linear_dependence_frobenius.to g, multiplicative_map_preserves_nilpotent.to g⟩

end fast_growing_bounds_algebraic.algebraic_group_decomposition
