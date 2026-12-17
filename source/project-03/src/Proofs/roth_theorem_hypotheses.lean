import Proofs.germ_height_bound
import Proofs.roth_theorem_height
import Proofs.height_bound_roth_hypotheses

namespace bounded_height_framework.V.height_bound_roth_theorem
open bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding

structure main_hypotheses_structure_height_bound_roth_theorem : Prop where
  growth_hierarchy_axioms_hold : growth_hierarchy_axioms_number_field_approximation_and_witt_vectors
  bounded : polynomial_l1_norm_height
  parameters : ∀ a, jacobian_determinant_valuation_bounds a (tower_growth_function_number_field_approximation_and_witt_vectors a)^[81]
  option_eval_helper : adelic_transcendence_setup.weighted_family.finite_place_evaluation
  prodLift_x : One.padic_valuation_row_ops
  minpoly : height_bound_framework_2.weighted_family.minpoly_coeff_height_bound_height_bounds_transfer
  height_sum_diophantine_approximation_framework_2_2 : height_bound_algebraic_independence.weighted_height_inequality
  quot : induction_scheme_wrapper_number_field_approximation_and_witt_vectors height_bound_from_witness
  tangent : induction_scheme_wrapper_number_field_approximation_and_witt_vectors unique_witness_height_bound
  root : induction_scheme_wrapper_number_field_approximation_and_witt_vectors parametrized_height_bounds.log_height_bounds_2

structure dual_hypotheses_prop_structure : Prop where
  option_eval_helper : distance_completeness.is_valuation_ring
  dual : distance_completeness.derivations_existence_statement
  wronskian_to_basis_cond : valuation_derivation_wronskian_2 → derivation_basis_valuation_condition

structure setup_hypotheses_prop_structure : Prop where
  complement : main_dichotomy_result_height_bound_roth_theorem_2
  main_result_height_bound_roth_theorem_8 : place_determinant_log_bounds
  log_height_evaluation_bound_holds : rational_multiplicative_height_bound
  germ_transfer_property_holds : germ_transfer_property
  main_theorem_implication_chain_module : generic_polynomial_substitution
  module_bundle_instantiation : padic_norm_log_bounds
  main_elimination_result_height_bound_roth_theorem : derivation_chain_rule_and_jacobian
  instance_height_bound_roth_theorem : derives_height_transfer_from_hypotheses
  derives_dichotomy_from_hypotheses_height_bound_roth_theorem_3 : diophantine_approximation_growth_bounds
  main_theorem_instance_height_bound_roth_theorem : exponential_growth_bounds_3
  alias_of_main_bound : option_polynomial_equiv_lemmas
  main_result_module_2 : arithmetic_power_inequalities
  main_result_53 : derives_final_conclusion
  opaque_implication_chain : implication_to_frame_existence
  conjecture_f_complexity_bound : ackermann_bound_and_interpolation

structure conclusion_hypotheses_prop_structure : Prop where
  main_theorem_assembly_height_bound_roth_theorem : valuation_derivation_wronskian
  germ_adjoin_propagation_implication : germ_implication_a
  main_result_height_bound_roth_theorem_6 : finiteness_of_special_set
  main_theorem_germ : germ_implication_b
  nonarchimedean_valuation_module_instance : nonarchimedean_root_bounds
  main_result_height_bound_roth_theorem_5 : germ_implication_d
  main_result_height_bound_roth_theorem_4 : germ_implication_e
  trivial_theorem_2 : germ_implication_f
  subfield_closure_instance : point_to_germ_realization
  module_main_theorem_height_bound_roth_theorem : valuation_derivation_wronskian_2
  opaque_prop_implies_height_bound_roth_theorem : germ_weight_and_complexity_bounds
  main_theorem_37 : lift_preserves_property_4
  arith_bound_instance : iterated_exp_bounds

theorem main_result_part_one_height_bound_roth_theorem (t : combined_conclusion_height_bound_roth_theorem) (k : main_hypotheses_structure_height_bound_roth_theorem) (s : setup_hypotheses_prop_structure) : main_height_bound_theorem_height_bound_roth_theorem_3 :=
  s.main_result_53
    (s.main_theorem_instance_height_bound_roth_theorem k.minpoly t.reg t.extension t.mult t.adjoin
      (s.derives_dichotomy_from_hypotheses_height_bound_roth_theorem_3 k.bounded t.reg t.mult s.germ_transfer_property_holds
        (s.main_theorem_implication_chain_module k.growth_hierarchy_axioms_hold k.bounded k.parameters t.extension t.above)
        (s.instance_height_bound_roth_theorem t.reg t.extension t.mult s.log_height_evaluation_bound_holds s.germ_transfer_property_holds t.lift t.basis
          (s.module_bundle_instantiation k.option_eval_helper k.prodLift_x t.ball))
        (s.main_elimination_result_height_bound_roth_theorem t.reg t.linear t.dependent)
        s.complement
        (s.main_result_height_bound_roth_theorem_8 k.option_eval_helper)))
    (s.alias_of_main_bound k.growth_hierarchy_axioms_hold k.bounded k.height_sum_diophantine_approximation_framework_2_2 k.quot k.tangent k.root) (s.main_result_module_2 t.mult)

theorem main_result_part_two_height_bound_roth_theorem (t : combined_conclusion_height_bound_roth_theorem) (k : main_hypotheses_structure_height_bound_roth_theorem) (s : setup_hypotheses_prop_structure) : height_bound_conjunction_for_g :=
  ⟨s.opaque_implication_chain t.reg t.extension t.above t.dependent (main_result_part_one_height_bound_roth_theorem t k s), s.conjecture_f_complexity_bound k.bounded (main_result_part_one_height_bound_roth_theorem t k s)⟩

theorem main_combined_conclusion (t : combined_conclusion_height_bound_roth_theorem) (k : main_hypotheses_structure_height_bound_roth_theorem) (k' : dual_hypotheses_prop_structure) (s : conclusion_hypotheses_prop_structure) (h : main_height_bound_theorem_height_bound_roth_theorem_3) :
    explicit_diophantine_bound_height_bound_roth_theorem_2 ∧ threshold_hypothesis_conjunction :=
  have transfer := s.nonarchimedean_valuation_module_instance k'.option_eval_helper t.reg t.eqn_poly
  have adjoin_subalgebra := s.main_result_height_bound_roth_theorem_5 k'.option_eval_helper t.reg transfer
  have wronskian_to_basis_cond := k'.wronskian_to_basis_cond s.module_main_theorem_height_bound_roth_theorem
  s.arith_bound_instance
    (s.opaque_prop_implies_height_bound_roth_theorem k'.option_eval_helper k'.dual t.reg s.subfield_closure_instance wronskian_to_basis_cond (s.germ_adjoin_propagation_implication t.reg t.dependent) s.main_result_height_bound_roth_theorem_6
      (s.main_theorem_germ t.reg t.linear) adjoin_subalgebra (s.main_result_height_bound_roth_theorem_4 k'.option_eval_helper t.reg t.linear transfer)
      (s.trivial_theorem_2 k'.option_eval_helper k.growth_hierarchy_axioms_hold k.bounded k.root t.reg t.dependent transfer)
      (s.main_theorem_assembly_height_bound_roth_theorem k'.option_eval_helper t.reg t.linear t.dependent))
    h (s.main_theorem_37 k'.option_eval_helper k'.dual s.subfield_closure_instance wronskian_to_basis_cond adjoin_subalgebra)

end bounded_height_framework.V.height_bound_roth_theorem
