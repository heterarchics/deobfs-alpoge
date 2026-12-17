import Proofs.sextic_valuation_bound

namespace bounded_height_framework.valuation_bound_main_theorem

def statement_triple_implies_integral : Prop :=
  cubic_form_nonzero_solution → Integral

def implies_valuation_bound_main_theorem : Prop :=
  schneider_transcendence_height.finite_solution_set_property_schneider_transcendence_height_2 → bounded_valuation_set_finite

def double_implies : Prop :=
  valuation_bound_property_valuation_bound_main_theorem → bounded_valuation_set_finite → finitely_generated_zero_set

def jacobian_criterion_and_field_adjoin_construction : Prop :=
  Integral → finitely_generated_zero_set → no_principal_generator

def discriminant_prime_bound : Prop :=
  schneider_transcendence_height.alg_closed_kahler_algebraic → derivation_integral_closure

def conclusion_b_transcendental_quadratic_derivation : Prop :=
  transcendental_discrete_valuation → finite_place_integrality → valuation_square_membership_implies_adjoin → derivation_integral_closure → derivation_valuation_transcendental_quadratic

def conclusion_c_determinant_valuation_bound : Prop :=
  schneider_transcendence_height.ax_schneider_transcendence → derivation_determinant_valuation_bound_valuation_bound_main_theorem

def derivation_and_valuation_properties : Prop :=
  schneider_transcendence_height.weight_bounded_pointwise_existence → schneider_transcendence_height.ax_schneider_transcendence → derivation_determinant_valuation_bound_valuation_bound_main_theorem → graded_trace_decomposition

def conclusion_e_valuation_comap_algebraicity_transfer : Prop :=
  schneider_transcendence_height.ax_schneider_transcendence → valuation_property_comap_preservation → subfield_valuation_trichotomy → derivation_integral_closure → derivation_valuation_transcendental_quadratic → graded_trace_decomposition → alg_closed_independent_replacement → integrality_cone_fundamental_theory

def conclusion_f_implication : Prop :=
  cubic_form_nonzero_solution → alg_closed_adjoin_characterization

def bounded_ramification_sets : Prop :=
  transcendental_discrete_valuation → finite_place_integrality → valuation_square_membership_implies_adjoin → discr_divisibility_subset

def conclusion_h_negation_implication : Prop :=
  schneider_transcendence_height.weight_bounded_pointwise_existence → schneider_transcendence_height.ax_schneider_transcendence → transcendental_discrete_valuation → derivation_integral_closure → valuation_property_negation

def conclusion_i_valuation_consequence_implication : Prop :=
  transcendental_discrete_valuation → subfield_valuation_trichotomy → integrality_cone_fundamental_theory → alg_closed_adjoin_characterization → valuation_extension_algebraic_agreement → discr_divisibility_subset → valuation_property_negation → alg_closed_valuation_consequence

structure valuation_subring_axioms : Prop where
  cubic_nonzero : cubic_form_nonzero_solution
  integral : statement_triple_implies_integral
  valuation_bound_prop : valuation_bound_property_valuation_bound_main_theorem
  implies_val_bound : implies_valuation_bound_main_theorem
  double_implies_2 : double_implies
  no_intermediate_field : jacobian_criterion_and_field_adjoin_construction
  h_transcendental_val : transcendental_discrete_valuation
  radical : finite_place_integrality
  valuation_square_membership_implies_adjoin_2 : valuation_square_membership_implies_adjoin
  valuation_comap_preserved : valuation_property_comap_preservation
  subfield_val_trichotomy : subfield_valuation_trichotomy
  quotient_formally_unramified_five_adic_dvr_construction : discriminant_prime_bound
  specific_quartic_polynomial : conclusion_b_transcendental_quadratic_derivation
  conclusion_valuation_bound : conclusion_c_determinant_valuation_bound
  vertical : derivation_and_valuation_properties
  alg_closed_replacement : alg_closed_independent_replacement
  integrality_cone : conclusion_e_valuation_comap_algebraicity_transfer
  conclusion_f_3 : conclusion_f_implication
  valuation_agreement : valuation_extension_algebraic_agreement
  multiplicity : bounded_ramification_sets
  inverse_pair_rational_function_pair_instance_2 : conclusion_h_negation_implication
  valuation_conclusion : conclusion_i_valuation_consequence_implication

theorem conclude_chain_from_structure (s : valuation_subring_axioms)
    (finite_solution_set_property_schneider_transcendence_height_3 : schneider_transcendence_height.finite_solution_set_property_schneider_transcendence_height_2)
    (h_aeval_inj_height : schneider_transcendence_height.alg_closed_kahler_algebraic)
    (localFrame : schneider_transcendence_height.ax_schneider_transcendence)
    (evaluation : schneider_transcendence_height.weight_bounded_pointwise_existence) :
    Integral ∧ alg_closed_valuation_consequence ∧ finitely_generated_zero_set ∧ no_principal_generator := by
  have cubic_nonzero : cubic_form_nonzero_solution :=
    s.cubic_nonzero
  have integral : Integral :=
    s.integral cubic_nonzero
  have valuation_bound_prop : valuation_bound_property_valuation_bound_main_theorem :=
    s.valuation_bound_prop
  have implies_val_bound : bounded_valuation_set_finite :=
    s.implies_val_bound finite_solution_set_property_schneider_transcendence_height_3
  have double_implies_2 : finitely_generated_zero_set :=
    s.double_implies_2 valuation_bound_prop implies_val_bound
  have no_intermediate_field : no_principal_generator :=
    s.no_intermediate_field integral double_implies_2
  have h_transcendental_val : transcendental_discrete_valuation :=
    s.h_transcendental_val
  have radical : finite_place_integrality :=
    s.radical
  have valuation_square_membership_implies_adjoin_2 : valuation_square_membership_implies_adjoin :=
    s.valuation_square_membership_implies_adjoin_2
  have valuation_comap_preserved : valuation_property_comap_preservation :=
    s.valuation_comap_preserved
  have subfield_val_trichotomy : subfield_valuation_trichotomy :=
    s.subfield_val_trichotomy
  have quotient_formally_unramified_five_adic_dvr_construction : derivation_integral_closure :=
    s.quotient_formally_unramified_five_adic_dvr_construction h_aeval_inj_height
  have specific_quartic_polynomial : derivation_valuation_transcendental_quadratic :=
    s.specific_quartic_polynomial h_transcendental_val radical valuation_square_membership_implies_adjoin_2 quotient_formally_unramified_five_adic_dvr_construction
  have conclusion_valuation_bound : derivation_determinant_valuation_bound_valuation_bound_main_theorem :=
    s.conclusion_valuation_bound localFrame
  have vertical : graded_trace_decomposition :=
    s.vertical evaluation localFrame conclusion_valuation_bound
  have alg_closed_replacement : alg_closed_independent_replacement :=
    s.alg_closed_replacement
  have integrality_cone : integrality_cone_fundamental_theory :=
    s.integrality_cone localFrame valuation_comap_preserved subfield_val_trichotomy quotient_formally_unramified_five_adic_dvr_construction specific_quartic_polynomial vertical alg_closed_replacement
  have conclusion_f_3 : alg_closed_adjoin_characterization :=
    s.conclusion_f_3 cubic_nonzero
  have valuation_agreement : valuation_extension_algebraic_agreement :=
    s.valuation_agreement
  have multiplicity : discr_divisibility_subset :=
    s.multiplicity h_transcendental_val radical valuation_square_membership_implies_adjoin_2
  have inverse_pair_rational_function_pair_instance_2 : valuation_property_negation :=
    s.inverse_pair_rational_function_pair_instance_2 evaluation localFrame h_transcendental_val quotient_formally_unramified_five_adic_dvr_construction
  have valuation_conclusion : alg_closed_valuation_consequence :=
    s.valuation_conclusion h_transcendental_val subfield_val_trichotomy integrality_cone conclusion_f_3 valuation_agreement multiplicity inverse_pair_rational_function_pair_instance_2
  exact ⟨integral, valuation_conclusion, double_implies_2, no_intermediate_field⟩

end bounded_height_framework.valuation_bound_main_theorem
