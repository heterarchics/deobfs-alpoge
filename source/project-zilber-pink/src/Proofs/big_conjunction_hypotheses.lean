import Proofs.group_action_invariance_3
import Proofs.subspace_rational_lift
import Proofs.domain_equiv_transfer

set_option autoImplicit false
namespace automorphic_transfer_framework.C
open almost_complex_lattice_automorphic

theorem big_conjunction_under_full_hypotheses (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (y : auxiliary_hypotheses_bundle_automorphic_transfer_framework) (trace_nonneg_from_posdef : local_contractibility) (l1 : dimension_and_lattice_properties) (w_is_grade_zero : countable_cover_property) (emb : embedding_existence_automorphic_transfer_framework) (dom : weight_inclusion) (aut : structural_axioms) (analytic_implies_invariance_instance : separation_and_eigenvalue_conditions) (grp : ring_structure_axiom)
    (measurable_set_inclusion_from_theta_theta_operator_algebra_3 : theta_function_space_inclusion) (weight_ker_subgroup : gamma_function_space_inclusion) (mod : property_existence_and_separation) (alg : property_dimension_bound) (height_of_evaluation : bijection_correspondence_property) (span_powers_eq_adjoin : closure_under_relation) (S : zeta_measure_structure) (existence_of_nonzero_scalar_j : is_good_set_automorphic_transfer_framework S) (zp : main_subgroup_property) :
    def_main_conjecture ∧ def_maximal_existence ∧ def_density_implication :=
  have t := good_tuple_structure_polynomial_representation_and_determinant_solvers.local_ring_lift_condition a x.lv y.pd trace_nonneg_from_posdef l1 w_is_grade_zero emb dom aut analytic_implies_invariance_instance grp measurable_set_inclusion_from_theta_theta_operator_algebra_3 weight_ker_subgroup (kernel_structure_data_valuation_integrality_spectral.transfer_existence_from_elements a x y trace_nonneg_from_posdef) height_of_evaluation span_powers_eq_adjoin ring_hom_commutes.pointwise_special_singleton_equivalence mod alg ⟨S, existence_of_nonzero_scalar_j⟩
  ⟨t, ring_hom_commutes.matrix_block_embedding.1 zp, ring_hom_commutes.matrix_block_embedding.2 ring_hom_commutes.pointwise_special_singleton_equivalence t⟩

end automorphic_transfer_framework.C
