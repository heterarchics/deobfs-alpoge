import Proofs.germ_valuation_structure

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.germ_structure_main_theorem
open coefficient_bundle (pair_with_step_bound)
open root_continuation_monodromy (root_continuity_axiom puiseux_root_resolution)

def manifold_axiom_to_approximation : Prop := germ_factorization_property → nonvanishing_implies_approximation_property

def implication_chain_to_germ_structure_main_theorem_2 : Prop := root_continuity_axiom → puiseux_root_resolution → germ_factorization_property → field_extension_trace_bound

def pair_step_bound_to_hahn_liftability : Prop := pair_with_step_bound → hahn_series_liftability

def implication_chain_to_germ_structure_main_theorem_3 : Prop := pair_with_step_bound → germ_factorization_property → lattice_approximation → hahn_series_liftability → deformation_existence_property

def implication_chain_to_germ_structure_main_theorem_4 : Prop := pair_with_step_bound → field_extension_trace_bound → splitting_and_finiteness_property

def implication_to_result : Prop := pair_with_step_bound → splitting_and_finiteness_property → differential_operator_structure

def differential_operator_implies_valuation_condition : Prop := differential_operator_structure → has_nat_size

def pair_with_step_bound_implies_integral_closure : Prop := pair_with_step_bound → integral_closure_property_germ_structure_main_theorem

def pair_with_step_bound_implies_integrally_closed_image : Prop := pair_with_step_bound → integrally_closed_image_property

def long_implication_chain_to_analytic_continuation_bound_germ_structure_main_theorem : Prop := admissible_axioms → pair_with_step_bound → germ_structure_exists → germ_factorization_property → nonvanishing_implies_approximation_property → deformation_existence_property → splitting_and_finiteness_property → differential_operator_structure → has_nat_size → integral_closure_property_germ_structure_main_theorem → integrally_closed_image_property → height_bound_via_log_differences

structure valuation_subring_axioms : Prop where
  over_valuation_subring : germ_structure_exists
  manifold_implies : germ_factorization_property
  nonvanishing_implies_approx : manifold_axiom_to_approximation
  imp_chain_to_main : implication_chain_to_germ_structure_main_theorem_2
  lattice_approximation_2 : lattice_approximation
  hahn_liftability : pair_step_bound_to_hahn_liftability
  main_implication_15 : implication_chain_to_germ_structure_main_theorem_3
  field_prop : implication_chain_to_germ_structure_main_theorem_4
  triple_from_pair : implication_to_result
  size : differential_operator_implies_valuation_condition
  h_step_bound_impl : pair_with_step_bound_implies_integral_closure
  implies_int_closed : pair_with_step_bound_implies_integrally_closed_image
  analytic_continuation_from_axioms : long_implication_chain_to_analytic_continuation_bound_germ_structure_main_theorem

theorem main_conclusion_from_structure_germ_structure_main_theorem (admissible_axioms_2 : admissible_axioms) (cells : pair_with_step_bound) (root_continuity_axiom_2 : root_continuity_axiom) (puiseux_root_resolution_theorem : puiseux_root_resolution) (h : valuation_subring_axioms) :
    height_bound_via_log_differences := by
  have over_valuation_subring : germ_structure_exists := h.over_valuation_subring
  have manifold_implies : germ_factorization_property := h.manifold_implies
  have nonvanishing_implies_approx : nonvanishing_implies_approximation_property := h.nonvanishing_implies_approx manifold_implies
  have imp_chain_to_main : field_extension_trace_bound := h.imp_chain_to_main root_continuity_axiom_2 puiseux_root_resolution_theorem manifold_implies
  have lattice_approximation_2 : lattice_approximation := h.lattice_approximation_2
  have hahn_liftability : hahn_series_liftability := h.hahn_liftability cells
  have main_implication_15 : deformation_existence_property := h.main_implication_15 cells manifold_implies lattice_approximation_2 hahn_liftability
  have field_prop : splitting_and_finiteness_property := h.field_prop cells imp_chain_to_main
  have triple_from_pair : differential_operator_structure := h.triple_from_pair cells field_prop
  have size : has_nat_size := h.size triple_from_pair
  have h_step_bound_impl : integral_closure_property_germ_structure_main_theorem := h.h_step_bound_impl cells
  have implies_int_closed : integrally_closed_image_property := h.implies_int_closed cells
  have analytic_continuation_from_axioms : height_bound_via_log_differences := h.analytic_continuation_from_axioms admissible_axioms_2 cells over_valuation_subring manifold_implies nonvanishing_implies_approx main_implication_15 field_prop triple_from_pair size h_step_bound_impl implies_int_closed
  exact analytic_continuation_from_axioms

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.germ_structure_main_theorem
