import Proofs.integral_covering_lifting

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.zeta_function_structure
open coefficient_bundle

def implication_to_adic_valuation_main_theorems : Prop := pair_with_step_bound → integral_closure_condition_integral_closure_valuation_correspondence

def compound_implication_to : Prop := pair_with_step_bound → integral_closure_property_integral_covering_and_lifting → integral_closure_condition_integral_closure_valuation_correspondence → discriminant_isomorphism_transfer

def pair_step_bound_implies_frame_scaling_properties : Prop := pair_with_step_bound → coherent_pair_property

def final_conclusion_power_of_two_bounds : Prop := pair_with_step_bound → unitary_approximation_setup

def chain_implies_main_system_definition : Prop := pair_with_step_bound → discriminant_isomorphism_transfer → coherent_pair_property → unitary_approximation_setup → main_system_definition

def extended_chain_implies_derivation_valuation_ring_preservation : Prop := adelic_structure.conductor_properties_conjecture → pair_with_step_bound → coherent_pair_property → unitary_approximation_setup → derivation_integral_closure → local_to_global_transfer_integral_covering_and_lifting

def chain_implies_epsilon_bound_propagation : Prop := pair_with_step_bound → coherent_pair_property → unitary_approximation_setup → local_to_global_transfer_integral_covering_and_lifting → epsilon_bound_propagation

def triple_implication_box_twist_to_chart_valuation : Prop := entropy_admissibility → admissible_axioms → chart_valuation_bound_transfer

def pairwise_implication_sieve_to_system_property_transfer : Prop := unitary_approximation_setup → chart_valuation_bound_transfer → system_property_transfer_prop

structure valuation_subring_axioms : Prop where
  integral_covering_prop : integral_closure_property_integral_covering_and_lifting
  val_ev_dominated_by_const : implication_to_adic_valuation_main_theorems
  maximal : compound_implication_to
  scale_power_two : pair_step_bound_implies_frame_scaling_properties
  theorem_power_of_two_bounds : final_conclusion_power_of_two_bounds
  chain_implies_def : chain_implies_main_system_definition
  quotient_formally_unramified_five_adic_dvr_construction : derivation_integral_closure
  h_chain_implies_val_ring : extended_chain_implies_derivation_valuation_ring_preservation
  epsilon_bound_propagation_2 : chain_implies_epsilon_bound_propagation
  coeff_bound_min : triple_implication_box_twist_to_chart_valuation
  pairwise_sieve_transfer : pairwise_implication_sieve_to_system_property_transfer
  prop_implication_10 : prop_implication_i_statement

theorem valuation_subring_axioms.top (s : valuation_subring_axioms)
    (f_is_additive : entropy_admissibility)
    (admissible_axioms_2 : admissible_axioms)
    (h_conductor_props : adelic_structure.conductor_properties_conjecture)
    (cells : pair_with_step_bound) : reduced_arithmetic_data := by
  have integral_covering_prop : integral_closure_property_integral_covering_and_lifting := s.integral_covering_prop
  have val_ev_dominated_by_const : integral_closure_condition_integral_closure_valuation_correspondence := s.val_ev_dominated_by_const cells
  have maximal : discriminant_isomorphism_transfer := s.maximal cells integral_covering_prop val_ev_dominated_by_const
  have scale_power_two : coherent_pair_property := s.scale_power_two cells
  have theorem_power_of_two_bounds : unitary_approximation_setup := s.theorem_power_of_two_bounds cells
  have chain_implies_def : main_system_definition := s.chain_implies_def
    cells maximal scale_power_two theorem_power_of_two_bounds
  have quotient_formally_unramified_five_adic_dvr_construction : derivation_integral_closure := s.quotient_formally_unramified_five_adic_dvr_construction
  have h_chain_implies_val_ring : local_to_global_transfer_integral_covering_and_lifting := s.h_chain_implies_val_ring
    h_conductor_props cells scale_power_two theorem_power_of_two_bounds quotient_formally_unramified_five_adic_dvr_construction
  have epsilon_bound_propagation_2 : epsilon_bound_propagation := s.epsilon_bound_propagation_2
    cells scale_power_two theorem_power_of_two_bounds h_chain_implies_val_ring
  have coeff_bound_min : chart_valuation_bound_transfer := s.coeff_bound_min f_is_additive admissible_axioms_2
  have pairwise_sieve_transfer : system_property_transfer_prop := s.pairwise_sieve_transfer theorem_power_of_two_bounds coeff_bound_min
  have prop_implication_10 : prop_implication_i_statement := s.prop_implication_10
  exact ⟨chain_implies_def, epsilon_bound_propagation_2, pairwise_sieve_transfer, prop_implication_10⟩

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.zeta_function_structure
