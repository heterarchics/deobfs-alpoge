import Proofs.iterate_frobenius_bound
import Proofs.poly_growth_integrality
import Proofs.subgroup_iterate_finiteness
import Proofs.torsion_coprime_membership

set_option autoImplicit false
namespace combined_hypotheses_implications
open fast_growing_bounds_algebraic fast_growing_bounds_algebraic.J field_axiom_consequences
theorem theta_bound_existence (h : zeta_frobenius_hypotheses.combined_hypotheses_zeta_frobenius_hypotheses_2) : measure_minkowski_constructions :=
  have o := exists_witness_bounded_search_witness h
  Q.H.theta_bound_existence (implies_axiom_bundle_field_properties_4 o) (subobject_property_three_instance o) (automorphic_function_algebra_from_structure o) (object_implies_property_b2 o) (subgroup_finiteness_property_base o) (height_submodule_existence_from_axioms o) (theta_zeta_existence h)
theorem inductive_step_iterated (h : zeta_frobenius_hypotheses.combined_hypotheses_zeta_frobenius_hypotheses_2) : iterative_sequence_structure :=
  have o := exists_witness_bounded_search_witness h
  scaling h fun F k => galois_stability_and_bound_framework.extended_iterate_finite_decomposition o (galois_stability_and_bound_framework.sl2_triple_quadratic_forms.compatible_structure_canonical_family (implies_axiom_bundle_field_properties_4 o) (object_implies_property_b2 o) (subobject_property_three_instance o) (subgroup_finiteness_property_base o) (galois_stability_and_bound_framework.fiber_norm_scaling o)) F (k 0 (by decide)).1.to_onnf_abbrev.1
    (iterate_three_eq_compose F ▸ (k 3 (by decide)).2.1) (iterate_four_eq_compose F ▸ (k 4 (by decide)).2.1) (iterate_four_eq_compose F ▸ (k 4 (by decide)).1)
end combined_hypotheses_implications
