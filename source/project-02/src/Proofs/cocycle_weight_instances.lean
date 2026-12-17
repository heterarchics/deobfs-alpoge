import Proofs.opaque_order_implication
import Proofs.group_presentation_sym2
import Proofs.artin_hasse_cocycle
import Proofs.word_map_inverse_properties
import Proofs.group_cocycle_chain
import Proofs.stepwise_walk_properties
import Proofs.cocycle_weight_difference
import Proofs.group_cocycle_axioms
import Proofs.edge_coloring_trace
import Proofs.coloring_automorphism_split
import Proofs.bounded_list_permutation_2
import Proofs.group_cocycle_valuation
import Proofs.cocycle_artin_hasse_chain
import Proofs.minimal_period_expansion
import Proofs.involution_group_word_eval
import Proofs.action_fixed_point_periodicity
import Proofs.cocycle_weight_difference_3
import Proofs.alternating_pair_obstruction
import Proofs.coordinate_hom_subgroup
import Proofs.involution_cocycle_weight
import Proofs.valuation_antisymmetry
import Proofs.swap_diagonal_involutions
import Proofs.cocycle_weight_difference_2
import Proofs.group_action_stabilizer_2

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.cocycle_weight_difference
open group_cocycle_and_valuation_axioms

theorem seq_elem : valuation_subring_axioms where
  erase := equivariance_property_main
  hypothesis_implies_triviality := main_4
  sep_preservation := separation_preservation_from_hypotheses
  h_diagonal_obstruction := main_conclusion_diagonal_pair_obstruction
  column_monotonicity := main_result_226
  hypothesis_implies_witness := conclusion_f_main
  factorial_divisibility := main_result_227
  conj_invariance := conjugation_invariance_main_result
  curve_implies_cocycle := curve_properties_axiom_implies_cocycle_existence
  h_nonfixed_exists := curve_properties_implies_cocycle_existence

theorem feasible_set_def : hypothesis_bundle_cocycle_weight_difference := by
  have o := Order.seq_elem
  have normalForm := o.normalForm
  have branch := o.branch normalForm
  have order_weight_prop_6 := o.order_weight_prop_6 normalForm branch (o.integral_power_in_subalgebra normalForm branch)
  have order_weight := o.order_weight normalForm branch
  have transvection_ext := o.transvection_ext
  have vanishing_ideal_implies_cocycle_axioms_2 := group_cocycle_and_valuation_axioms.cocycle_action_axioms_from_vanishing_power_ideal normalForm
  have artin_hasse_axioms := group_cocycle_and_valuation_axioms.artin_hasse_properties_from_identity_group_cocycle_and_valuation_axioms vanishing_ideal_implies_cocycle_axioms_2
  have prop_chain_to_e_2 := group_cocycle_and_valuation_axioms.main_theorem_chain_to_e normalForm branch order_weight vanishing_ideal_implies_cocycle_axioms_2
  have pair_swap_implies_iso := group_cocycle_and_valuation_axioms.main_result_183 normalForm branch transvection_ext vanishing_ideal_implies_cocycle_axioms_2 prop_chain_to_e_2
  have least := group_cocycle_and_valuation_axioms.prop_chain_to_k_holds normalForm branch vanishing_ideal_implies_cocycle_axioms_2
  have chain := group_cocycle_and_valuation_axioms.main_theorem_9 normalForm branch order_weight_prop_6 vanishing_ideal_implies_cocycle_axioms_2 least
  have prop_chain_to_o_2 := group_cocycle_and_valuation_axioms.instance_group_cocycle_and_valuation_axioms order_weight_prop_6 vanishing_ideal_implies_cocycle_axioms_2 chain
  have restricted_log_height_good_points_derivations := group_cocycle_and_valuation_axioms.main_theorem_statement_group_cocycle_and_valuation_axioms normalForm branch vanishing_ideal_implies_cocycle_axioms_2 least
  have h_cocycle_preservation := group_cocycle_and_valuation_axioms.main_prop_chain_to_aa_result normalForm branch order_weight_prop_6 vanishing_ideal_implies_cocycle_axioms_2 chain
  have exists_normal_filtration := group_cocycle_and_valuation_axioms.main_result_group_cocycle_and_valuation_axioms_3 normalForm vanishing_ideal_implies_cocycle_axioms_2 artin_hasse_axioms
  exact ⟨normalForm, branch, order_weight_prop_6, o.order_weight_properties o.support_var, transvection_ext, o.induction_on_perms, vanishing_ideal_implies_cocycle_axioms_2, artin_hasse_axioms,
    pair_swap_implies_iso, chain, prop_chain_to_o_2, restricted_log_height_good_points_derivations, h_cocycle_preservation, exists_normal_filtration⟩

theorem type_instance_cocycle_weight_difference_3 : reduced_hypotheses_structure := seq_elem.top feasible_set_def

theorem valuation_subring_conditions_hold : valuation_subring_conditions where
  apply_swaps_along_list := feasible_set_def.vanishing_ideal_implies_cocycle_axioms_2
  carry := feasible_set_def.artin_hasse_axioms
  lift d V _ _ ε π φ ε' h hd hf := type_instance_cocycle_weight_difference_3.conj_invariance d V ε π φ ε' h hf fun i hi => absurd hi (hd i)
  prop_chain_5 := main_result_group_cocycle_and_valuation_axioms_2 feasible_set_def.normalForm feasible_set_def.branch feasible_set_def.vanishing_ideal_implies_cocycle_axioms_2 feasible_set_def.chain feasible_set_def.restricted_log_height_good_points_derivations
  flat := prop_chain_to_u_result feasible_set_def.vanishing_ideal_implies_cocycle_axioms_2 feasible_set_def.artin_hasse_axioms feasible_set_def.chain
  fix := cocycle_inductive_approximation_chain feasible_set_def.normalForm feasible_set_def.branch feasible_set_def.vanishing_ideal_implies_cocycle_axioms_2 feasible_set_def.chain feasible_set_def.restricted_log_height_good_points_derivations
  twist d V _ _ ε m col φ l _ := type_instance_cocycle_weight_difference_3.factorial_divisibility d V ε m col φ l
  group d V _ _ ε v h := type_instance_cocycle_weight_difference_3.h_nonfixed_exists d V ε v h.2

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.cocycle_weight_difference
