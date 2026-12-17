import Proofs.group_action_induction

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.cocycle_weight_difference
open Order group_cocycle_and_valuation_axioms

structure hypothesis_bundle_cocycle_weight_difference : Prop where
  normalForm : rigidity_property
  branch : tower_solution
  order_weight_prop_6 : holds_for_generators
  order_weight_properties : order_cocycle_existence
  transvection_ext : transvection_extension
  induction_on_perms : induction_on_permutations
  vanishing_ideal_implies_cocycle_axioms_2 : cocycle_action_axioms
  artin_hasse_axioms : isomorphism_relation_axioms
  pair_swap_implies_iso : pair_swap_implies_isomorphism
  chain : chain_of_boxes
  prop_chain_to_o_2 : non_cancellation_axiom
  restricted_log_height_good_points_derivations : length_formula_axioms
  h_cocycle_preservation : automorphism_cocycle_preservation
  exists_normal_filtration : exists_antitone_normal_subgroup_filtration

def hypothesis_bundle_implies_equivariance : Prop := hypothesis_bundle_cocycle_weight_difference → equivariance_property_resolution_approximation_system

def hypothesis_bundle_implies_fixed_point_triviality : Prop := hypothesis_bundle_cocycle_weight_difference → fixed_point_triviality

def hypothesis_bundle_implies_separation_preservation : Prop := hypothesis_bundle_cocycle_weight_difference → equivariance_property_resolution_approximation_system → fixed_point_triviality → separation_preservation

def hypothesis_bundle_implies_diagonal_pair_obstruction : Prop := hypothesis_bundle_cocycle_weight_difference → diagonal_pair_obstruction

def hypothesis_bundle_implies_column_monotonicity_transfer : Prop := hypothesis_bundle_cocycle_weight_difference → equivariance_property_resolution_approximation_system → column_monotonicity_transfer

def hypothesis_bundle_implies_nonfixed_witness : Prop := hypothesis_bundle_cocycle_weight_difference → nonfixed_witness

def hypothesis_bundle_implies_factorial_divisibility_fixed : Prop := hypothesis_bundle_cocycle_weight_difference → nonfixed_witness → factorial_divisibility_implies_fixed

def hypothesis_bundle_implies_conjugation_invariance : Prop := hypothesis_bundle_cocycle_weight_difference → conjugation_invariance_resolution_approximation_system

def curve_properties_imply_cocycle_existence : Prop := hypothesis_bundle_cocycle_weight_difference → cocycle_existence

def prop_a_b_implies_c : Prop := hypothesis_bundle_cocycle_weight_difference → nonfixed_witness → cocycle_existence → nonfixed_structure_existence

structure valuation_subring_axioms : Prop where
  erase : hypothesis_bundle_implies_equivariance
  hypothesis_implies_triviality : hypothesis_bundle_implies_fixed_point_triviality
  sep_preservation : hypothesis_bundle_implies_separation_preservation
  h_diagonal_obstruction : hypothesis_bundle_implies_diagonal_pair_obstruction
  column_monotonicity : hypothesis_bundle_implies_column_monotonicity_transfer
  hypothesis_implies_witness : hypothesis_bundle_implies_nonfixed_witness
  factorial_divisibility : hypothesis_bundle_implies_factorial_divisibility_fixed
  conj_invariance : hypothesis_bundle_implies_conjugation_invariance
  curve_implies_cocycle : curve_properties_imply_cocycle_existence
  h_nonfixed_exists : prop_a_b_implies_c

structure reduced_hypotheses_structure : Prop where
  erase : equivariance_property_resolution_approximation_system
  sep_preservation : separation_preservation
  h_diagonal_obstruction : diagonal_pair_obstruction
  column_monotonicity : column_monotonicity_transfer
  factorial_divisibility : factorial_divisibility_implies_fixed
  conj_invariance : conjugation_invariance_resolution_approximation_system
  h_nonfixed_exists : nonfixed_structure_existence

theorem valuation_subring_axioms.top (h : valuation_subring_axioms) (feasible_set_def : hypothesis_bundle_cocycle_weight_difference) : reduced_hypotheses_structure := by
  have erase : equivariance_property_resolution_approximation_system := h.erase feasible_set_def
  have hypothesis_implies_triviality : fixed_point_triviality := h.hypothesis_implies_triviality feasible_set_def
  have sep_preservation : separation_preservation := h.sep_preservation feasible_set_def erase hypothesis_implies_triviality
  have h_diagonal_obstruction : diagonal_pair_obstruction := h.h_diagonal_obstruction feasible_set_def
  have column_monotonicity : column_monotonicity_transfer := h.column_monotonicity feasible_set_def erase
  have hypothesis_implies_witness : nonfixed_witness := h.hypothesis_implies_witness feasible_set_def
  have factorial_divisibility : factorial_divisibility_implies_fixed := h.factorial_divisibility feasible_set_def hypothesis_implies_witness
  have conj_invariance : conjugation_invariance_resolution_approximation_system := h.conj_invariance feasible_set_def
  have curve_implies_cocycle : cocycle_existence := h.curve_implies_cocycle feasible_set_def
  have h_nonfixed_exists : nonfixed_structure_existence := h.h_nonfixed_exists feasible_set_def hypothesis_implies_witness curve_implies_cocycle
  exact ⟨erase, sep_preservation, h_diagonal_obstruction, column_monotonicity, factorial_divisibility, conj_invariance, h_nonfixed_exists⟩

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.cocycle_weight_difference
