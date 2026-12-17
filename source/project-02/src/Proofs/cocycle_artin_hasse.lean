import Proofs.swap_transport_word

namespace bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms
open Order

def vanishing_ideal_implies_cocycle_axioms : Prop := rigidity_property → cocycle_action_axioms

def cocycle_axioms_implies_artin_hasse_properties : Prop := cocycle_action_axioms → isomorphism_relation_axioms

def prop_chain_to_e : Prop := rigidity_property → tower_solution → transvection_preserves_invariant → cocycle_action_axioms → generator_swap_laws

def prop_chain_to_g : Prop := rigidity_property → tower_solution → transvection_extension → cocycle_action_axioms → generator_swap_laws → pair_swap_implies_isomorphism

def prop_chain_to_i : Prop := transvection_extension → induction_on_permutations → cocycle_action_axioms → isomorphism_relation_axioms → pair_swap_implies_isomorphism → generator_map_implies_isomorphism

def prop_chain_to_k : Prop := rigidity_property → tower_solution → cocycle_action_axioms → height_and_divisor_axioms

def prop_chain_to_m : Prop := rigidity_property → tower_solution → holds_for_generators → cocycle_action_axioms → height_and_divisor_axioms → chain_of_boxes

def prop_chain_to_o : Prop := holds_for_generators → cocycle_action_axioms → chain_of_boxes → non_cancellation_axiom

def prop_chain_to_q : Prop := rigidity_property → tower_solution → cocycle_action_axioms → height_and_divisor_axioms → length_formula_axioms

def prop_chain_to_s : Prop := rigidity_property → tower_solution → cocycle_action_axioms → chain_of_boxes → length_formula_axioms → permutation_cycle_identities

def prop_chain_to_u : Prop := cocycle_action_axioms → isomorphism_relation_axioms → chain_of_boxes → column_fixing_implies_inner

def prop_chain_to_w : Prop := rigidity_property → tower_solution → cocycle_action_axioms → chain_of_boxes → length_formula_axioms → stabilizer_of_fixed_point

def prop_chain_to_y : Prop := cocycle_action_axioms → chain_of_boxes → existence_of_stabilized_element

def prop_chain_to_aa : Prop := rigidity_property → tower_solution → holds_for_generators → cocycle_action_axioms → chain_of_boxes → automorphism_cocycle_preservation

def prop_chain_to_ac : Prop := holds_for_generators → cocycle_action_axioms → non_cancellation_axiom → existence_of_stabilized_element → automorphism_cocycle_preservation → geometric_data

def prop_chain_to_ae : Prop := order_cocycle_existence → holds_for_generators → cocycle_action_axioms → isomorphism_relation_axioms → chain_of_boxes → exists_invariant_real_valued_cocycle

def full_implication_chain_to_normal_subgroup_filtration : Prop := rigidity_property → cocycle_action_axioms → isomorphism_relation_axioms → exists_antitone_normal_subgroup_filtration

def seven_prop_implication_chain : Prop := holds_for_generators → cocycle_action_axioms → isomorphism_relation_axioms → chain_of_boxes → existence_of_stabilized_element → exists_invariant_real_valued_cocycle → exists_antitone_normal_subgroup_filtration → nonempty_solution_under_negation

structure valuation_subring_axioms : Prop where
  vanishing_ideal_implies_cocycle_axioms_2 : vanishing_ideal_implies_cocycle_axioms
  artin_hasse_axioms : cocycle_axioms_implies_artin_hasse_properties
  prop_chain_to_e_2 : prop_chain_to_e
  pair_swap_implies_iso : prop_chain_to_g
  chain_to_i : prop_chain_to_i
  least : prop_chain_to_k
  chain : prop_chain_to_m
  prop_chain_to_o_2 : prop_chain_to_o
  restricted_log_height_good_points_derivations : prop_chain_to_q
  prop_chain_5 : prop_chain_to_s
  prop_chain_to_u_2 : prop_chain_to_u
  fix : prop_chain_to_w
  prop_chain_to_y_2 : prop_chain_to_y
  h_cocycle_preservation : prop_chain_to_aa
  twist : prop_chain_to_ac
  prop_chain_to_ae_2 : prop_chain_to_ae
  exists_normal_filtration : full_implication_chain_to_normal_subgroup_filtration
  seven_prop_chain : seven_prop_implication_chain

structure valuation_subring_conditions : Prop where
  apply_swaps_along_list : cocycle_action_axioms
  carry : isomorphism_relation_axioms
  lift : generator_map_implies_isomorphism
  prop_chain_5 : permutation_cycle_identities
  flat : column_fixing_implies_inner
  fix : stabilizer_of_fixed_point
  twist : geometric_data
  group : nonempty_solution_under_negation

theorem height_one_implies_valuation_subring (o : Order.valuation_subring_axioms) (h : valuation_subring_axioms) : valuation_subring_conditions := by
  have normalForm := o.normalForm
  have branch := o.branch normalForm
  have order_weight_prop_6 := o.order_weight_prop_6 normalForm branch (o.integral_power_in_subalgebra normalForm branch)
  have order_weight := o.order_weight normalForm branch
  have transvection_ext := o.transvection_ext
  have induction_on_perms := o.induction_on_perms
  have order_weight_properties := o.order_weight_properties o.support_var
  have vanishing_ideal_implies_cocycle_axioms_2 : cocycle_action_axioms := h.vanishing_ideal_implies_cocycle_axioms_2 normalForm
  have artin_hasse_axioms : isomorphism_relation_axioms := h.artin_hasse_axioms vanishing_ideal_implies_cocycle_axioms_2
  have prop_chain_to_e_2 : generator_swap_laws := h.prop_chain_to_e_2 normalForm branch order_weight vanishing_ideal_implies_cocycle_axioms_2
  have pair_swap_implies_iso : pair_swap_implies_isomorphism := h.pair_swap_implies_iso normalForm branch transvection_ext vanishing_ideal_implies_cocycle_axioms_2 prop_chain_to_e_2
  have chain_to_i : generator_map_implies_isomorphism := h.chain_to_i transvection_ext induction_on_perms vanishing_ideal_implies_cocycle_axioms_2 artin_hasse_axioms pair_swap_implies_iso
  have least : height_and_divisor_axioms := h.least normalForm branch vanishing_ideal_implies_cocycle_axioms_2
  have chain : chain_of_boxes := h.chain normalForm branch order_weight_prop_6 vanishing_ideal_implies_cocycle_axioms_2 least
  have prop_chain_to_o_2 : non_cancellation_axiom := h.prop_chain_to_o_2 order_weight_prop_6 vanishing_ideal_implies_cocycle_axioms_2 chain
  have restricted_log_height_good_points_derivations : length_formula_axioms := h.restricted_log_height_good_points_derivations normalForm branch vanishing_ideal_implies_cocycle_axioms_2 least
  have prop_chain_5 : permutation_cycle_identities := h.prop_chain_5 normalForm branch vanishing_ideal_implies_cocycle_axioms_2 chain restricted_log_height_good_points_derivations
  have prop_chain_to_u_2 : column_fixing_implies_inner := h.prop_chain_to_u_2 vanishing_ideal_implies_cocycle_axioms_2 artin_hasse_axioms chain
  have fix : stabilizer_of_fixed_point := h.fix normalForm branch vanishing_ideal_implies_cocycle_axioms_2 chain restricted_log_height_good_points_derivations
  have prop_chain_to_y_2 : existence_of_stabilized_element := h.prop_chain_to_y_2 vanishing_ideal_implies_cocycle_axioms_2 chain
  have h_cocycle_preservation : automorphism_cocycle_preservation := h.h_cocycle_preservation normalForm branch order_weight_prop_6 vanishing_ideal_implies_cocycle_axioms_2 chain
  have twist : geometric_data := h.twist order_weight_prop_6 vanishing_ideal_implies_cocycle_axioms_2 prop_chain_to_o_2 prop_chain_to_y_2 h_cocycle_preservation
  have prop_chain_to_ae_2 : exists_invariant_real_valued_cocycle := h.prop_chain_to_ae_2 order_weight_properties order_weight_prop_6 vanishing_ideal_implies_cocycle_axioms_2 artin_hasse_axioms chain
  have exists_normal_filtration : exists_antitone_normal_subgroup_filtration := h.exists_normal_filtration normalForm vanishing_ideal_implies_cocycle_axioms_2 artin_hasse_axioms
  have seven_prop_chain : nonempty_solution_under_negation := h.seven_prop_chain order_weight_prop_6 vanishing_ideal_implies_cocycle_axioms_2 artin_hasse_axioms chain prop_chain_to_y_2 prop_chain_to_ae_2 exists_normal_filtration
  exact ⟨vanishing_ideal_implies_cocycle_axioms_2, artin_hasse_axioms, chain_to_i, prop_chain_5, prop_chain_to_u_2, fix, twist, seven_prop_chain⟩

end bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms
