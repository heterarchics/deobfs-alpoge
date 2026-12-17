import Proofs.height_conjecture_bundle
import Proofs.ackermann_finite_classification_bounds
import Proofs.uniform_height_bound_6
import Proofs.constructible_set_data
import Proofs.alg_dependence_criterion
import Proofs.schmidt_bass_height_bound
import Proofs.valuation_extension_axioms
import Proofs.scheme_valuation_cover

namespace bounded_height_framework.scheme_height_bounds.boundary_divisor_structure

open smooth_proper_integral_curve

theorem derivation_extension_algebraic_characterization_result : derivation_nondegeneracy := schmidt_bass_implies_main height_conjecture_bundle.combined_height_bound_conclusion_height_conjecture_bundle_2.2.1

theorem uniform_height_bound_for_genus_at_least_two (g : ℕ) (h : 2 ≤ g) : uniform_height_bound_conjecture_field_extension_valuation g := ackermann_growth_property.uniform_height_bound_for_genus_at_least_two h

theorem scheme_data_property : Scheme.scheme_data_bundle :=
  have a := conjunction_of_all_conditions_bundle.opaque_instance_construction (seq_elem.before basic_structure_holds)
  have b := derivation_interpolation_data.main_construction instance_field_extension_valuation_5 a height_bound_conjectures_2.adelic_structure.place_multiplicity_product_formula
  have s := derivation_interpolation_data.seq_elem
  ⟨a.words', a.valuation_subring_separation_zariski_covering_transcendence, a.sections', a.dvr_faltings, a.smooth_rel_dim1_property_2, a.valuation_local_props, b.field_morphism_lift, b.lindelof_match,
    instance_field_extension_valuation_5.h_indep_implies_scaling a b.analytic_solution_set, b.powers, b.subring_membership_2, a.conjecture_main_props, a.transcendental_valuation, a.valuation_props,
    a.preserves_trans_degree, a.number_field_compositum_3, s.birational_main_implies b, s.lift_preserves_bound_2 b, s.scheme_construction b (s.scheme_field_implication b), s.scheme_construction_implies b⟩

theorem psi_fibre_iff : extended_structure_field_extension_valuation ∧ derivation_interpolation_data.every_presentation_admits_compatible_derivation ∧ derivation_interpolation_data.frobenius_energy_measure ∧ derivation_interpolation_data.cramer_rule_determinant ∧ derivation_interpolation_data.local_smoothness_from_nonzero_derivation :=
  have a := seq_elem.before basic_structure_holds
  have b := derivation_interpolation_data.main_construction instance_field_extension_valuation_5 (conjunction_of_all_conditions_bundle.opaque_instance_construction a) height_bound_conjectures_2.adelic_structure.place_multiplicity_product_formula
  have s := derivation_interpolation_data.seq_elem
  ⟨a, s.scheme_field_implication b, s.birational_main_implies b, s.lift_preserves_bound_2 b, s.birational_implies_main b⟩

theorem change : base_change_compatibility_condition := base_change_compatibility_condition_holds

end bounded_height_framework.scheme_height_bounds.boundary_divisor_structure
