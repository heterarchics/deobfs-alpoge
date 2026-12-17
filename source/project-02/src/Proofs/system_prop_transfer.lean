import Proofs.system_encoding_descent

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting
open Cone coefficient_bundle

def system_property_transfer_prop : Prop := entropy_admissibility → admissible_axioms → pair_with_step_bound → holds_for_all_encodings System.entropy_admissibility → descent_to_finitely_generated_subalgebra_integral_covering_and_lifting → height_bound_via_log_differences →
    main_conjecture → logarithmic_growth_bound_resolution_approximation_system → holds_for_all_encodings System.system_cone_property

def prop_implication_i_statement : Prop := adelic_structure.conductor_properties_conjecture → existence_of_encoding_system → holds_for_all_encodings System.entropy_admissibility → holds_for_all_encodings System.differential_operator_structure →
    cone_system_growth_condition (fun s => ack 18 (s + 5)) → epsilon_bound_propagation → explicit_height_bound_integral_covering_and_lifting ∧ main_uniform_bound_conjecture

theorem derives_conjunction_from_all_hypotheses (f_is_additive : entropy_admissibility) (curve_decomposition_on_zero_set : admissible_axioms) (tensor_add_subgroup_closure : adelic_structure.conductor_properties_conjecture) (cells : pair_with_step_bound)
    (galois_invariant_subfield : existence_of_encoding_system) (chain_implies_def : holds_for_all_encodings System.entropy_admissibility) (pullback_finite : descent_to_finitely_generated_subalgebra_integral_covering_and_lifting) (valuation_scaling_existence_valuation_ring_core : height_bound_via_log_differences)
    (sub_fin_succ : main_conjecture) (logarithmic_growth_bound_instance : logarithmic_growth_bound_resolution_approximation_system) (weights : system_property_transfer_prop) (triple_from_pair : cone_implies_main)
    (height : cone_system_growth_condition fun s => ack 18 (s + 5)) (encoding_height_bound : epsilon_bound_propagation) (last : prop_implication_i_statement) :
    explicit_height_bound_integral_covering_and_lifting ∧ main_uniform_bound_conjecture :=
  last tensor_add_subgroup_closure galois_invariant_subfield chain_implies_def (fun g S Q co cell hg h => triple_from_pair Q (chain_implies_def g S Q co cell hg h)
    (weights f_is_additive curve_decomposition_on_zero_set cells chain_implies_def pullback_finite valuation_scaling_existence_valuation_ring_core sub_fin_succ logarithmic_growth_bound_instance g S Q co cell hg h)) height encoding_height_bound

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting
