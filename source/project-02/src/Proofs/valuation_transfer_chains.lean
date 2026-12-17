import Proofs.generic_point_specialization

open bounded_height_framework.V.extended_scheme_height_properties

namespace bounded_height_framework.height_valuation_transfer

def implication_chain_coordinate_to_valuation_extension : Prop := coordinate_ring_property → height_one_prime_is_valuation_subring → dvr_residue_field_finite → height_bound_valuation_framework

def valuation_integrality_derivations : Prop := coordinate_ring_property → height_one_valuation_membership → height_one_prime_is_valuation_subring → prime_spectrum_membership_transfer

def valuation_factorization_implies_finite_nonunit_subrings_height_valuation_transfer_2 : Prop := dvr_residue_field_finite → finite_nonunit_valuation_subrings

def implication_chain_to_germ_structure_main_theorem_3 : Prop := coordinate_ring_property → height_one_prime_is_valuation_subring → germ_implicit_function → deformation_existence_property

def valuation_subring_extension_implies_intermediate_field_embedding : Prop := height_bound_valuation_framework → intermediate_field_valuation_embedding

def long_implication_chain_to_intermediate_field_transfer : Prop := exists_smooth_refinement → exists_finite_dimensional → special_inverse_set → height_bound_valuation_framework → finite_nonunit_valuation_subrings → valuation_comap_preserves_property_height_valuation_transfer_3 → submodule_filtration_floor_decomposition → deformation_existence_property →
    intermediate_field_valuation_embedding → intermediate_field_structure_transfer

def transcendence_basis_implies_chart_point_condition : Prop := gluing_data_structure_effective_nullstellensatz_projective → local_kahler_spanning → unit_ratio_condition

def prop_chain_to_m : Prop := gluing_data_structure_effective_nullstellensatz_projective → chain_of_boxes

def transcendence_basis_implies_wronskian_valuation_equivalence : Prop := gluing_data_structure_effective_nullstellensatz_projective → algebraic_independence_valuation_equivalence

def transcendence_basis_and_approximation_implies_wronskian_decomposition : Prop := gluing_data_structure_effective_nullstellensatz_projective → chain_of_boxes → wronskian_decomposition_over_set

def implication_non_indep_bounded_to_order : Prop := germ_implicit_function → Order

def implication_valuation_factorization_to_level_weight_formula : Prop := dvr_residue_field_finite → level_weight_valuation_formula

def implication_chain_seven_hypotheses_to_transfer_property : Prop := dvr_residue_field_finite → prime_spectrum_membership_transfer → unit_ratio_condition → has_laurent_expansion_property → wronskian_decomposition_over_set → Order → level_weight_valuation_formula →
    transfer_property_main_height_valuation_transfer

def implication_main_valuation_to_algebraic_dependence_transfer : Prop := main_valuation_theorem_height_valuation_transfer → dvr_residue_field_finite → chain_of_boxes → valuation_subring_existence_statement → algebraic_dependence_transfer_height_valuation_transfer

def implication_main_valuation_to_lift_intermediate_field : Prop := main_valuation_theorem_height_valuation_transfer → nonempty_subvariety_preservation_height_valuation_transfer_3 → lift_to_intermediate_field

def implication_refinement_to_empty_diagram_property : Prop := exists_smooth_refinement → special_inverse_set → submodule_filtration_floor_decomposition → empty_diagram_property

def implication_chain_six_hypotheses_to_diagram_relation_equivalence : Prop := special_inverse_set → intermediate_field_structure_transfer → transfer_property_main_height_valuation_transfer → valuation_bound_property_height_valuation_transfer → algebraic_dependence_transfer_height_valuation_transfer → lift_to_intermediate_field → diagram_relation_equivalence

def implication_chain_eight_hypotheses_to_diophantine_characterization : Prop := gluing_data_structure_effective_nullstellensatz_projective → main_valuation_theorem_height_valuation_transfer → intermediate_field_structure_transfer → algebraic_independence_valuation_equivalence → transfer_property_main_height_valuation_transfer → algebraic_dependence_transfer_height_valuation_transfer →
    lift_to_intermediate_field → diagram_relation_equivalence → characterization_of_diophantine_condition

def chain_condition_height_valuation_transfer : Prop := exists_smooth_refinement → conjunction_of_bounds → exists_finite_dimensional → algebraic_independence_valuation_equivalence → algebraic_dependence_transfer_height_valuation_transfer → lift_to_intermediate_field →
    empty_diagram_property → diagram_relation_equivalence → characterization_of_diophantine_condition → field_pair_property_characterization

def discrete_condition : Prop := gluing_data_structure_effective_nullstellensatz_projective → dvr_residue_field_finite → transcendental_adjoin_condition

def lift_preserves_prop_j_height_valuation_transfer : Prop := conjunction_of_bounds → specialized_aeval_points → finite_dg_structure

def definition_condition : Prop := unit_ratio_condition → dual_number_ring_specialization_property_height_valuation_transfer_2 → specialized_aeval_points → specialization_existence_from_generic_point

def constants_condition : Prop := exists_finite_dimensional → finite_dg_structure → specialization_existence_from_generic_point → finite_set_coefficient_descent → specialization_from_finite_set

def transfer_constants_condition : Prop := specialization_from_finite_set → valuation_aeval_commutes → homogeneous_polynomial_nonvanishing_condition → homogeneous_polynomial_existence_char_zero

def transfer_full_condition : Prop := characterization_of_diophantine_condition → diagram_relation_equivalence → specialization_from_finite_set → valuation_aeval_commutes → homogeneous_polynomial_nonvanishing_condition → height_bound_with_finite_places_height_valuation_transfer_2 →
    auxiliary_height_bound_with_finite_set

def simplified_transfer_condition : Prop := characterization_of_diophantine_condition → diagram_relation_equivalence → counterexample_dense_tuple_level_two

structure boundary_divisor_structure : Prop where
  exists_smooth_refinement_2 : exists_smooth_refinement
  resultant_jacobian_embedding : coordinate_ring_property
  parameters : conjunction_of_bounds
  generate : local_kahler_spanning
  is_valuation_subring : height_one_prime_is_valuation_subring
  height_one_valuation_membership_2 : height_one_valuation_membership
  valuation_bound_11 : main_valuation_theorem_height_valuation_transfer
  differentials : gluing_data_structure_effective_nullstellensatz_projective

structure valuation_subring_axioms : Prop where
  trdeg : exists_finite_dimensional
  centre : special_inverse_set
  discrete : dvr_residue_field_finite
  combined_height_bound_conclusion_valuation_transcendence : implication_chain_coordinate_to_valuation_extension
  dvr_characterization_of_range : valuation_integrality_derivations
  finiteSupport : valuation_factorization_implies_finite_nonunit_subrings_height_valuation_transfer_2
  restriction : valuation_comap_preserves_property_height_valuation_transfer_3
  refine : submodule_filtration_floor_decomposition
  dependent : germ_implicit_function
  main_implication_15 : implication_chain_to_germ_structure_main_theorem_3
  valuation_implies_embedding : valuation_subring_extension_implies_intermediate_field_embedding
  torsion_subgroup_trivial : long_implication_chain_to_intermediate_field_transfer
  psi_eval_dense_set_cover_map : transcendence_basis_implies_chart_point_condition
  expand : has_laurent_expansion_property
  chain : prop_chain_to_m
  delta_implies_algebraic_independence : transcendence_basis_implies_wronskian_valuation_equivalence
  transcendence_implies_wronskian : transcendence_basis_and_approximation_implies_wronskian_decomposition
  order : implication_non_indep_bounded_to_order
  valuation_factorization : implication_valuation_factorization_to_level_weight_formula
  chain_seven_to_transfer : implication_chain_seven_hypotheses_to_transfer_property
  val_transfer_bound : valuation_bound_property_height_valuation_transfer
  valuation_subring_4 : valuation_subring_existence_statement
  valuation_to_dependence_transfer : implication_main_valuation_to_algebraic_dependence_transfer
  nonempty_preservation : nonempty_subvariety_preservation_height_valuation_transfer_3
  baseField : implication_main_valuation_to_lift_intermediate_field
  implication_to_empty_diagram : implication_refinement_to_empty_diagram_property
  diagram_relation_equivalence_proof : implication_chain_six_hypotheses_to_diagram_relation_equivalence
  characterization_of_diophantine_condition_proof : implication_chain_eight_hypotheses_to_diophantine_characterization
  field_pair_property_characterization_proof : chain_condition_height_valuation_transfer
  transcendental_adjoin_condition_proof : discrete_condition
  specialization_transfer : dual_number_ring_specialization_property_height_valuation_transfer_2
  quotient_mk_xb_eq_one_and_sigma_vanishes : specialized_aeval_points
  simple : lift_preserves_prop_j_height_valuation_transfer
  def_condition : definition_condition
  definition : finite_set_coefficient_descent
  constants_cond : constants_condition
  constants : valuation_aeval_commutes
  invertible_matrix_opens : homogeneous_polynomial_nonvanishing_condition
  height_valuation_transfer_2 : height_bound_with_finite_places_height_valuation_transfer_2
  no_intermediate_field : no_principal_generator
  transfer : transcendence_height_bounds
  transfer_constants : transfer_constants_condition
  auxiliary_height_bound_with_finite_set_proof : transfer_full_condition
  counterexample_dense_tuple_level_two_proof : simplified_transfer_condition

theorem empty_extension_bound_holds (h : conjunction_of_bounds) {L K : Type} [Field L] [CharZero L] [Field K] [Algebra L K]
    {X : auxiliary_polynomial_system_height_bound_transcendence L K} {n : ℕ} (hn : has_transcendence_basis L K n) (hX : smooth_locus_def X) :
    admissible_system (delta_structure.empty X) n :=
  ⟨hn, hX, fun j => j.elim0, fun b q hq => (h L K X n b q hn hX hq).elim fun z hz =>
    ⟨z, fun j => j.elim0, hz, fun j => j.elim0, fun j => j.elim0⟩⟩

theorem empty_set_function_characterization {L K F : Type} [Field L] [Field K] [Algebra L K] [Field F] [Algebra F L] (X : auxiliary_polynomial_system_height_bound_transcendence L K) :
    {y : Fin (X.M + 1) → F | valuation_ring_solution_bound (delta_structure.empty X) ∅ y} =
      {y | is_special_point_height_valuation_transfer X (algebraMap F L ∘ y)} :=
  Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, fun j => j.elim0, fun j => j.elim0, fun _ _ j => j.elim0⟩⟩

theorem top_intermediate_field_is_fg (F : Type) [Field F] [NumberField F] : (⊤ : IntermediateField ℚ F).FG :=
  IntermediateField.fg_of_noetherian ⊤

theorem conclude_chain_from_structure (i : boundary_divisor_structure) (s : valuation_subring_axioms) : main_density_implication ∧ polynomial_witness_exists_height_valuation_transfer_3 ∧ admissible_implies_no_dense_specialization_height_valuation_transfer_3 ∧ auxiliary_height_bound_for_subvariety ∧
    auxiliary_height_bound_with_finite_set ∧ characterization_of_diophantine_condition ∧ field_pair_property_characterization ∧ counterexample_dense_tuple_level_two ∧ transcendental_adjoin_condition ∧ diagram_relation_equivalence := by
  have trdeg : exists_finite_dimensional := s.trdeg
  have centre : special_inverse_set := s.centre
  have discrete : dvr_residue_field_finite := s.discrete
  have combined_height_bound_conclusion_valuation_transcendence : height_bound_valuation_framework := s.combined_height_bound_conclusion_valuation_transcendence i.resultant_jacobian_embedding i.is_valuation_subring discrete
  have dvr_characterization_of_range : prime_spectrum_membership_transfer := s.dvr_characterization_of_range i.resultant_jacobian_embedding i.height_one_valuation_membership_2 i.is_valuation_subring
  have finiteSupport : finite_nonunit_valuation_subrings := s.finiteSupport discrete
  have restriction : valuation_comap_preserves_property_height_valuation_transfer_3 := s.restriction
  have refine : submodule_filtration_floor_decomposition := s.refine
  have dependent : germ_implicit_function := s.dependent
  have main_implication_15 : deformation_existence_property := s.main_implication_15 i.resultant_jacobian_embedding i.is_valuation_subring dependent
  have valuation_implies_embedding : intermediate_field_valuation_embedding := s.valuation_implies_embedding combined_height_bound_conclusion_valuation_transcendence
  have torsion_subgroup_trivial : intermediate_field_structure_transfer := s.torsion_subgroup_trivial i.exists_smooth_refinement_2 trdeg centre combined_height_bound_conclusion_valuation_transcendence finiteSupport restriction refine main_implication_15
    valuation_implies_embedding
  have psi_eval_dense_set_cover_map : unit_ratio_condition := s.psi_eval_dense_set_cover_map i.differentials i.generate
  have expand : has_laurent_expansion_property := s.expand
  have chain : chain_of_boxes := s.chain i.differentials
  have delta_implies_algebraic_independence : algebraic_independence_valuation_equivalence := s.delta_implies_algebraic_independence i.differentials
  have transcendence_implies_wronskian : wronskian_decomposition_over_set := s.transcendence_implies_wronskian i.differentials chain
  have order : Order := s.order dependent
  have valuation_factorization : level_weight_valuation_formula := s.valuation_factorization discrete
  have chain_seven_to_transfer : transfer_property_main_height_valuation_transfer := s.chain_seven_to_transfer discrete dvr_characterization_of_range psi_eval_dense_set_cover_map expand transcendence_implies_wronskian order
    valuation_factorization
  have val_transfer_bound : valuation_bound_property_height_valuation_transfer := s.val_transfer_bound
  have valuation_subring_4 : valuation_subring_existence_statement := s.valuation_subring_4
  have valuation_to_dependence_transfer : algebraic_dependence_transfer_height_valuation_transfer := s.valuation_to_dependence_transfer i.valuation_bound_11 discrete chain valuation_subring_4
  have nonempty_preservation : nonempty_subvariety_preservation_height_valuation_transfer_3 := s.nonempty_preservation
  have baseField : lift_to_intermediate_field := s.baseField i.valuation_bound_11 nonempty_preservation
  have implication_to_empty_diagram : empty_diagram_property := s.implication_to_empty_diagram i.exists_smooth_refinement_2 centre refine
  have diagram_relation_equivalence_proof : diagram_relation_equivalence := s.diagram_relation_equivalence_proof centre torsion_subgroup_trivial chain_seven_to_transfer val_transfer_bound valuation_to_dependence_transfer baseField
  have characterization_of_diophantine_condition_proof : characterization_of_diophantine_condition := s.characterization_of_diophantine_condition_proof i.differentials i.valuation_bound_11 torsion_subgroup_trivial delta_implies_algebraic_independence chain_seven_to_transfer
    valuation_to_dependence_transfer baseField diagram_relation_equivalence_proof
  have field_pair_property_characterization_proof : field_pair_property_characterization := s.field_pair_property_characterization_proof i.exists_smooth_refinement_2 i.parameters trdeg delta_implies_algebraic_independence
    valuation_to_dependence_transfer baseField implication_to_empty_diagram diagram_relation_equivalence_proof characterization_of_diophantine_condition_proof
  have transcendental_adjoin_condition_proof : transcendental_adjoin_condition := s.transcendental_adjoin_condition_proof i.differentials discrete
  have specialization_transfer : dual_number_ring_specialization_property_height_valuation_transfer_2 := s.specialization_transfer
  have quotient_mk_xb_eq_one_and_sigma_vanishes : specialized_aeval_points := s.quotient_mk_xb_eq_one_and_sigma_vanishes
  have simple : finite_dg_structure := s.simple i.parameters quotient_mk_xb_eq_one_and_sigma_vanishes
  have def_condition : specialization_existence_from_generic_point := s.def_condition psi_eval_dense_set_cover_map specialization_transfer quotient_mk_xb_eq_one_and_sigma_vanishes
  have definition : finite_set_coefficient_descent := s.definition
  have constants_cond : specialization_from_finite_set := s.constants_cond trdeg simple def_condition definition
  have constants : valuation_aeval_commutes := s.constants
  have invertible_matrix_opens : homogeneous_polynomial_nonvanishing_condition := s.invertible_matrix_opens
  have height_valuation_transfer_2 : height_bound_with_finite_places_height_valuation_transfer_2 := s.height_valuation_transfer_2
  have no_intermediate_field : no_principal_generator := s.no_intermediate_field
  have transfer : transcendence_height_bounds := s.transfer
  have transfer_constants : homogeneous_polynomial_existence_char_zero := s.transfer_constants constants_cond constants invertible_matrix_opens
  have auxiliary_height_bound_with_finite_set_proof : auxiliary_height_bound_with_finite_set := s.auxiliary_height_bound_with_finite_set_proof characterization_of_diophantine_condition_proof diagram_relation_equivalence_proof constants_cond constants invertible_matrix_opens height_valuation_transfer_2
  have counterexample_dense_tuple_level_two_proof : counterexample_dense_tuple_level_two := s.counterexample_dense_tuple_level_two_proof characterization_of_diophantine_condition_proof diagram_relation_equivalence_proof
  have rational_submodule_of_morphism : auxiliary_height_bound_for_subvariety := by
    intro L K _ _ _ _ X Δ n E Y hΔ hE
    obtain ⟨-, p, -, hp, -⟩ := id hE
    obtain ⟨-, h₃⟩ := characterization_of_diophantine_condition_proof L K X Δ n hΔ
    obtain ⟨m, τ, f, hf⟩ := (h₃ E p ⟨Y⟩ hp).1 hE
    obtain ⟨G, g, hG, h_nat_degree_lt, hfin⟩ :=
      transfer_constants L K X Δ p m E Y τ f hΔ.2.1 hp ((diagram_relation_equivalence_proof L K X Δ n p m _ _ hΔ).1 hf)
    refine ⟨G, g, hG, h_nat_degree_lt, fun F _ _ _ S => ?_, hfin⟩
    obtain ⟨T, -, hT⟩ := height_valuation_transfer_2 F S
    exact (hfin F T (top_intermediate_field_is_fg F)).subset fun Q ⟨hQ, y, hy, ih_witness⟩ => ⟨hQ, y, hT L K X Δ y hy, ih_witness⟩
  have dense : admissible_implies_no_dense_specialization_height_valuation_transfer_3 := by
    intro L K _ _ _ _ X Δ n hΔ
    constructor
    · intro F _ _ _ S hd E _ hE
      obtain ⟨⟨Y⟩, p, hp0, hp, -⟩ := id hE
      obtain ⟨G, g, hG, h_nat_degree_lt, hfin, -⟩ := rational_submodule_of_morphism L K X Δ n E Y hΔ hE
      exact no_intermediate_field L K X E Y p g G F _ hp0 hp hG h_nat_degree_lt (hfin F S) hd
    · intro F _ _ _ T hF hd E _ hE
      obtain ⟨⟨Y⟩, p, hp0, hp, -⟩ := id hE
      obtain ⟨G, g, hG, h_nat_degree_lt, -, hfin⟩ := rational_submodule_of_morphism L K X Δ n E Y hΔ hE
      exact no_intermediate_field L K X E Y p g G F _ hp0 hp hG h_nat_degree_lt (hfin F T hF) hd
  refine ⟨?_, ?_, dense, rational_submodule_of_morphism, auxiliary_height_bound_with_finite_set_proof, characterization_of_diophantine_condition_proof, field_pair_property_characterization_proof, counterexample_dense_tuple_level_two_proof, transcendental_adjoin_condition_proof, diagram_relation_equivalence_proof⟩
  · intro L K _ _ _ _ X F _ _ _ hF hd E hc hE
    obtain ⟨X', hX', -⟩ := i.exists_smooth_refinement_2 L K X
    obtain ⟨n, hn⟩ := trdeg L K ⟨X⟩
    obtain ⟨F', hF', hd'⟩ := transfer L K X X' F hF hd
    rw [← empty_set_function_characterization] at hd'
    exact (dense L K X' _ n (empty_extension_bound_holds i.parameters hn hX')).2 F' ∅ hF' hd' E hc (implication_to_empty_diagram L K X' E hE)
  · intro L K _ _ _ _ X E Y hX hE
    obtain ⟨n, hn⟩ := trdeg L K ⟨X⟩
    obtain ⟨G, g, hG, h_nat_degree_lt, -, hfin⟩ :=
      rational_submodule_of_morphism L K X _ n E Y (empty_extension_bound_holds i.parameters hn hX) (implication_to_empty_diagram L K X E hE)
    exact ⟨G, g, hG, h_nat_degree_lt, fun F _ _ _ hF => empty_set_function_characterization (F := F) X ▸ hfin F ∅ hF⟩

end bounded_height_framework.height_valuation_transfer
