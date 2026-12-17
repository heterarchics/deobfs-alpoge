import Proofs.wedge_integral_forms

open bounded_height_framework.height_valuation_transfer

namespace bounded_height_framework.schanuel_main

def prop_implication_a_lattice_reduction_main_2 : Prop := integrability_of_zero_divided_by_product_schanuel_main_2 → uniformly_bounded_params

def prop_implication_b_schanuel_main : Prop := integrability_of_zero_divided_by_product_schanuel_main_2 → uniformly_bounded_params → symmetry_data_matrix_quadratic_forms_3 → vanishing_of_sections

def pair_prop_dual : Prop := gluing_data_structure_effective_nullstellensatz_projective → Dual

def wedge_well_defined_implies_leibniz_rule : Prop := wedge_well_defined_property → wedge_Leibniz_property

def wedge_leibniz_implies_derivation_valuation_membership : Prop := wedge_Leibniz_property → derivation_valuation_membership_schanuel_main

def prop_implication_e_schanuel_main : Prop := dvr_residue_field_finite → germ_implicit_function → residue_field_derivation_reduction

def configuration_from_hypotheses : Prop := dvr_residue_field_finite → wedge_well_defined_property → wedge_Leibniz_property → wedge_trace_identity_schanuel_main_2 → matrix_split_data → residue_field_derivation_reduction → short_element_data

def implies_fg_condition : Prop := kaehler_differential_span_property → dvr_residue_field_finite → prime_spectrum_membership_transfer → Dual → wedge_trace_identity_schanuel_main_2 → derivation_valuation_membership_schanuel_main → short_element_data → bounded_height_number_field_structure

def cone_lift_preserves_embedding : Prop := specialized_aeval_points → evaluation_at_maximal_ideal

def prop_implication_i_schanuel_main : Prop := spec_map_vanishing → implicit_function_theorem_schanuel_main → evaluation_at_maximal_ideal → homogeneous_vanishing_and_dense_evaluation → base_nonvanishing_transfer

def evaluation_implies_differentiation_rule : Prop := evaluation_at_maximal_ideal → smooth_function_differentiation_rule

def prop_implication_k_schanuel_main : Prop := evaluation_at_maximal_ideal → scale_params → smooth_function_differentiation_rule → auxiliary_structure_neighborhood_homogeneous_units

def prop_implication_l_schanuel_main : Prop := wedge_trace_identity_schanuel_main_2 → evaluation_at_maximal_ideal → smooth_function_differentiation_rule → derivation_weighted_sum_identity

def prop_implication_m_schanuel_main : Prop := wedge_Leibniz_property → evaluation_at_maximal_ideal → derivation_comparison_proportionality

def prop_implication_n_schanuel_main : Prop := vanishing_of_sections → finset_sum_bound → wedge_Leibniz_property → evaluation_at_maximal_ideal → scale_params → homogeneous_vanishing_and_dense_evaluation → base_nonvanishing_transfer → smooth_function_differentiation_rule
    → auxiliary_structure_neighborhood_homogeneous_units → derivation_weighted_sum_identity → derivation_comparison_proportionality → derivation_combination_vanishes

def prop_implication_o_schanuel_main : Prop := exists_finite_dimensional → wedge_well_defined_property → Dual → wedge_base_change → main_implication_framework → witt_vector_coeff_bounds → transcendence_basis_extension_to_complex → ring_like_structure_on_relation → vanishing_sum_under_integrality_hypothesis

def conjecture_and_implies : Prop := exists_finite_dimensional → wedge_well_defined_property → Dual → wedge_base_change → main_implication_framework → eval_polynomial_at_z → valuation_wronskian_and_bounds → vanishing_sum_under_integrality_hypothesis → lattice_determinant_property

def decompose_prop_main_implication : Prop := exists_finite_dimensional → wedge_well_defined_property → Dual → bounded_weighted_integral_existence

def auxiliary_prop_1_main_implication : Prop := wedge_well_defined_property → valuation_wronskian_and_bounds → lattice_determinant_property → bounded_weighted_integral_existence → nonvanishing_implies_not_algebraic_independent

def auxiliary_prop_2_main_implication : Prop := wedge_well_defined_property → lattice_determinant_property → bounded_weighted_integral_existence → valuation_data_structure_transcendence_setup

def auxiliary_prop_3_main_implication : Prop := special_inverse_set → valuation_bound_property_height_valuation_transfer → characterization_of_diophantine_condition → valuation_data_structure_transcendence_setup → valuation_membership_from_structural_schanuel_main_2 → delta_condition_equivalence

def auxiliary_prop_4_main_implication : Prop := conjunction_of_bounds → exists_finite_dimensional → special_inverse_set → diagram_relation_equivalence → field_pair_property_characterization → valuation_data_structure_transcendence_setup →
    valuation_membership_from_structural_schanuel_main_2 → condition_equivalence_schanuel_main

structure boundary_divisor_structure : Prop where
  monomial : kaehler_differential_span_property
  equations : spec_map_vanishing
  differentials : gluing_data_structure_effective_nullstellensatz_projective
  parameters : conjunction_of_bounds
  trdeg : exists_finite_dimensional
  centre : special_inverse_set
  discrete : dvr_residue_field_finite
  dvr_characterization_of_range : prime_spectrum_membership_transfer
  dependent : germ_implicit_function
  quotient_mk_xb_eq_one_and_sigma_vanishes : specialized_aeval_points
  val_transfer_bound : valuation_bound_property_height_valuation_transfer
  diagram_relation_equivalence_proof : diagram_relation_equivalence
  characterization_of_diophantine_condition_proof : characterization_of_diophantine_condition
  field_pair_property_characterization_proof : field_pair_property_characterization

structure valuation_subring_axioms : Prop where
  integrability_result : integrability_of_zero_divided_by_product_schanuel_main_2
  parts : prop_implication_a_lattice_reduction_main_2
  change : symmetry_data_matrix_quadratic_forms_3
  h_antisymmetry : prop_implication_b_schanuel_main
  partition : finset_sum_bound
  implicit : implicit_function_theorem_schanuel_main
  wedge_well_defined : wedge_well_defined_property
  dual : pair_prop_dual
  wedge_leibniz : wedge_well_defined_implies_leibniz_rule
  wedge_trace_identity : wedge_trace_identity_schanuel_main_2
  transport : wedge_base_change
  extend : main_implication_framework
  embed : witt_vector_coeff_bounds
  map_polynomial_to_complex : transcendence_basis_extension_to_complex
  wedge_leibniz_implies_val_membership : wedge_leibniz_implies_derivation_valuation_membership
  split : matrix_split_data
  residueField : prop_implication_e_schanuel_main
  residue : configuration_from_hypotheses
  bounded : implies_fg_condition
  main_result_279 : cone_lift_preserves_embedding
  scale : scale_params
  h_homogeneous_vanishing : homogeneous_vanishing_and_dense_evaluation
  dual_prop_1 : prop_implication_i_schanuel_main
  witt_derivation_formula : evaluation_implies_differentiation_rule
  transition : prop_implication_k_schanuel_main
  h_atlas_condition : prop_implication_l_schanuel_main
  overlap : prop_implication_m_schanuel_main
  prop_implication_17 : prop_implication_n_schanuel_main
  instance_schanuel_main_2 : prop_implication_o_schanuel_main
  root : eval_polynomial_at_z
  wronskian_bounds : valuation_wronskian_and_bounds
  wedge : conjecture_and_implies
  decompose : decompose_prop_main_implication
  instance_schanuel_main_3 : auxiliary_prop_1_main_implication
  instance_schanuel_main_4 : auxiliary_prop_2_main_implication
  valuation_membership : valuation_membership_from_structural_schanuel_main_2
  instance_schanuel_main_5 : auxiliary_prop_3_main_implication
  instance_schanuel_main_6 : auxiliary_prop_4_main_implication

theorem bounded_implies_smooth_schanuel_main (bounded : bounded_height_number_field_structure) (prop_implication_17 : derivation_combination_vanishes) : ring_like_structure_on_relation := by
  have step : ∀ p, (∀ p', p = p' + 1 → wronskian_vanishing_over_complex p') → wronskian_vanishing_over_complex p := fun p ih K _ _ t c y D _ hK hn hω _ =>
    (bounded K p t c y ih hK hn hω).elim fun X hX => prop_implication_17 K X p t c y D hn hX.1 hX.2
  intro p
  induction p with
  | zero => exact step 0 fun _ h => absurd h (by omega)
  | succ p ih => exact step _ fun _ h => Nat.succ_injective h ▸ ih

theorem conclude_chain_from_structure (i : boundary_divisor_structure) (s : valuation_subring_axioms) :
    vanishing_sum_under_integrality_hypothesis ∧ nonvanishing_implies_not_algebraic_independent ∧ valuation_data_structure_transcendence_setup ∧ delta_condition_equivalence ∧ condition_equivalence_schanuel_main := by
  have integrability_result : integrability_of_zero_divided_by_product_schanuel_main_2 := s.integrability_result
  have parts : uniformly_bounded_params := s.parts integrability_result
  have change : symmetry_data_matrix_quadratic_forms_3 := s.change
  have h_antisymmetry : vanishing_of_sections := s.h_antisymmetry integrability_result parts change
  have partition : finset_sum_bound := s.partition
  have implicit : implicit_function_theorem_schanuel_main := s.implicit
  have wedge_well_defined : wedge_well_defined_property := s.wedge_well_defined
  have dual : Dual := s.dual i.differentials
  have wedge_leibniz : wedge_Leibniz_property := s.wedge_leibniz wedge_well_defined
  have wedge_trace_identity : wedge_trace_identity_schanuel_main_2 := s.wedge_trace_identity
  have transport : wedge_base_change := s.transport
  have extend : main_implication_framework := s.extend
  have embed : witt_vector_coeff_bounds := s.embed
  have map_polynomial_to_complex : transcendence_basis_extension_to_complex := s.map_polynomial_to_complex
  have wedge_leibniz_implies_val_membership : derivation_valuation_membership_schanuel_main := s.wedge_leibniz_implies_val_membership wedge_leibniz
  have split : matrix_split_data := s.split
  have residueField : residue_field_derivation_reduction := s.residueField i.discrete i.dependent
  have residue : short_element_data := s.residue i.discrete wedge_well_defined wedge_leibniz wedge_trace_identity split residueField
  have bounded : bounded_height_number_field_structure := s.bounded i.monomial i.discrete i.dvr_characterization_of_range dual wedge_trace_identity wedge_leibniz_implies_val_membership residue
  have main_result_279 : evaluation_at_maximal_ideal := s.main_result_279 i.quotient_mk_xb_eq_one_and_sigma_vanishes
  have scale : scale_params := s.scale
  have h_homogeneous_vanishing : homogeneous_vanishing_and_dense_evaluation := s.h_homogeneous_vanishing
  have dual_prop_1 : base_nonvanishing_transfer := s.dual_prop_1 i.equations implicit main_result_279 h_homogeneous_vanishing
  have witt_derivation_formula : smooth_function_differentiation_rule := s.witt_derivation_formula main_result_279
  have transition : auxiliary_structure_neighborhood_homogeneous_units := s.transition main_result_279 scale witt_derivation_formula
  have h_atlas_condition : derivation_weighted_sum_identity := s.h_atlas_condition wedge_trace_identity main_result_279 witt_derivation_formula
  have overlap : derivation_comparison_proportionality := s.overlap wedge_leibniz main_result_279
  have prop_implication_17 : derivation_combination_vanishes := s.prop_implication_17 h_antisymmetry partition wedge_leibniz main_result_279 scale h_homogeneous_vanishing dual_prop_1 witt_derivation_formula
    transition h_atlas_condition overlap
  have closed : ring_like_structure_on_relation := bounded_implies_smooth_schanuel_main bounded prop_implication_17
  have instance_schanuel_main_2 : vanishing_sum_under_integrality_hypothesis := s.instance_schanuel_main_2 i.trdeg wedge_well_defined dual transport extend embed map_polynomial_to_complex closed
  have root : eval_polynomial_at_z := s.root
  have wronskian_bounds : valuation_wronskian_and_bounds := s.wronskian_bounds
  have wedge : lattice_determinant_property := s.wedge i.trdeg wedge_well_defined dual transport extend root wronskian_bounds instance_schanuel_main_2
  have decompose : bounded_weighted_integral_existence := s.decompose i.trdeg wedge_well_defined dual
  have instance_schanuel_main_3 : nonvanishing_implies_not_algebraic_independent := s.instance_schanuel_main_3 wedge_well_defined wronskian_bounds wedge decompose
  have instance_schanuel_main_4 : valuation_data_structure_transcendence_setup := s.instance_schanuel_main_4 wedge_well_defined wedge decompose
  have valuation_membership : valuation_membership_from_structural_schanuel_main_2 := s.valuation_membership
  have instance_schanuel_main_5 : delta_condition_equivalence := s.instance_schanuel_main_5 i.centre i.val_transfer_bound i.characterization_of_diophantine_condition_proof instance_schanuel_main_4
    valuation_membership
  have instance_schanuel_main_6 : condition_equivalence_schanuel_main := s.instance_schanuel_main_6 i.parameters i.trdeg i.centre i.diagram_relation_equivalence_proof
    i.field_pair_property_characterization_proof instance_schanuel_main_4 valuation_membership
  exact ⟨instance_schanuel_main_2, instance_schanuel_main_3, instance_schanuel_main_4, instance_schanuel_main_5, instance_schanuel_main_6⟩

end bounded_height_framework.schanuel_main
