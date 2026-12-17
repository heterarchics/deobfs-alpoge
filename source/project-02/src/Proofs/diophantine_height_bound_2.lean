import Proofs.local_kahler_smooth
import Proofs.valuation_transport
import Proofs.valuation_power_vanishing
import Proofs.transcendence_basis_existence
import Proofs.valuation_subring_unique
import Proofs.valuation_noetherian
import Proofs.valuation_subring_props
import Proofs.coordinate_ring_height
import Proofs.valuation_subring_finite
import Proofs.valuation_alg_independence
import Proofs.scaled_tuple_valuation
import Proofs.valuation_ring_evaluation_3
import Proofs.valuation_prime_ideal_transfer
import Proofs.extended_residue_map
import Proofs.valuation_comap_transfer_2
import Proofs.kaehler_differential_span
import Proofs.kahler_differential_wedge
import Proofs.exterior_power_approximation
import Proofs.monomial_encoding_props
import Proofs.implication_chain_result
import Proofs.valuation_det_chain_rule
import Proofs.valuation_span_factorization
import Proofs.valuation_matrix_bound
import Proofs.valuation_unit_adjust
import Proofs.kahler_exterior_decomposition
import Proofs.valuation_comap_bounds
import Proofs.adjoin_linear_independence
import Proofs.algebraic_closure_adjoin
import Proofs.valuation_subring_transfer_2
import Proofs.transfer_diagram_relation
import Proofs.transcendence_specialization
import Proofs.regular_valuation_existence
import Proofs.valuation_tensor_membership
import Proofs.domination_and_derivations
import Proofs.homogeneous_dehomogenize
import Proofs.span_reindexing_cotangent
import Proofs.dehomogenization_charts
import Proofs.poly_coeff_hom_map
import Proofs.adjoin_field_polynomial_map
import Proofs.adjoin_subfield_transfer
import Proofs.homogeneous_poly_evaluation
import Proofs.valuation_subring_height
import Proofs.homogeneous_poly_extension
import Proofs.homogenize_transcendence
import Proofs.approximation_ring_transfer
import Proofs.transfer_condition_holds
import Proofs.transcendental_adjoin_diophantine

open bounded_height_framework.V.extended_scheme_height_properties

namespace bounded_height_framework.height_valuation_transfer

theorem seq_elem : valuation_subring_axioms where
  trdeg := exists_finite_dimensional_transcendence_basis
  centre := spec_map_valuation_centered
  discrete := valuation_factorization_main_result
  combined_height_bound_conclusion_valuation_transcendence := valuation_subring_basic_properties
  dvr_characterization_of_range := coordinate_ring_height_one_result
  finiteSupport := valuation_localization_correspondence
  restriction := alg_indep_valuation_transfer
  refine := scaled_tuple_construction
  dependent := valuation_ring_evaluation
  main_implication_15 := cone_map_germ_extension
  valuation_implies_embedding := valuation_subring_implies_intermediate_field_embedding
  torsion_subgroup_trivial := valuation_pullback_unit
  psi_eval_dense_set_cover_map := module_main
  expand := kahler_differential_expansion
  chain := main_theorem_9
  delta_implies_algebraic_independence := monomial_encoding_properties
  transcendence_implies_wronskian := implication_chain_10_result
  order := implication_chain_11_instance
  valuation_factorization := valuation_factorization_implies_level_weight_formula
  chain_seven_to_transfer := prop_implication_chain_13
  val_transfer_bound := valuation_bound_property_proof
  valuation_subring_4 := exterior_power_kahler_decomposition
  valuation_to_dependence_transfer := valuation_comap_and_bounds
  nonempty_preservation := adjoin_and_linear_independence
  baseField := algebraic_closure_adjoin
  implication_to_empty_diagram := main_refinement_condition
  diagram_relation_equivalence_proof := transfer_condition_implies_diagram_relation
  characterization_of_diophantine_condition_proof := expansion_condition_chain_holds
  field_pair_property_characterization_proof := main_result_20
  transcendental_adjoin_condition_proof := discrete_condition_main
  specialization_transfer := domination_and_quotient_derivations
  quotient_mk_xb_eq_one_and_sigma_vanishes := homogeneous_dehomogenization
  simple := span_cotangent_ideal
  def_condition := definition_condition_holds
  definition := map_add_hom_poly
  constants_cond := point_config_coefficient_descent
  constants := subfield_adjoin_construction
  invertible_matrix_opens := homogeneous_evaluation
  height_valuation_transfer_2 := finite_places_and_valuations
  no_intermediate_field := homogeneous_polynomial_extension
  transfer := transcendence_transfer_theorem
  transfer_constants := main_result_transfer_constants_condition
  auxiliary_height_bound_with_finite_set_proof := transfer_full_condition_holds
  counterexample_dense_tuple_level_two_proof := main_transfer_condition_result

theorem valuation_bound_for_all_extensions_height_valuation_transfer : main_density_implication := (conclude_chain_from_structure monomial_instance seq_elem).1

theorem polynomial_witness_exists_height_valuation_transfer_2 : polynomial_witness_exists_height_valuation_transfer_3 := (conclude_chain_from_structure monomial_instance seq_elem).2.1

theorem admissible_implies_no_dense_specialization_height_valuation_transfer_2 : admissible_implies_no_dense_specialization_height_valuation_transfer_3 := (conclude_chain_from_structure monomial_instance seq_elem).2.2.1

theorem auxiliary_height_bound_for_subvariety_proof : auxiliary_height_bound_for_subvariety := (conclude_chain_from_structure monomial_instance seq_elem).2.2.2.1

theorem auxiliary_height_bound_with_finite_set_proof : auxiliary_height_bound_with_finite_set := (conclude_chain_from_structure monomial_instance seq_elem).2.2.2.2.1

theorem characterization_of_diophantine_condition_proof : characterization_of_diophantine_condition := (conclude_chain_from_structure monomial_instance seq_elem).2.2.2.2.2.1

theorem field_pair_property_characterization_proof : field_pair_property_characterization := (conclude_chain_from_structure monomial_instance seq_elem).2.2.2.2.2.2.1

theorem counterexample_dense_tuple_level_two_proof : counterexample_dense_tuple_level_two := (conclude_chain_from_structure monomial_instance seq_elem).2.2.2.2.2.2.2.1

theorem transcendental_adjoin_condition_proof : transcendental_adjoin_condition := (conclude_chain_from_structure monomial_instance seq_elem).2.2.2.2.2.2.2.2.1

theorem diagram_relation_equivalence_proof : diagram_relation_equivalence := (conclude_chain_from_structure monomial_instance seq_elem).2.2.2.2.2.2.2.2.2

theorem auxiliary_height_bound_for_variety_proof : auxiliary_height_bound_for_variety :=
  have chain := main_theorem_9 monomial_instance.differentials
  have psi_eval_dense_set_cover_map := module_main monomial_instance.differentials monomial_instance.generate
  main_result_height_valuation_transfer monomial_instance.differentials chain
    (prop_implication_chain_13 valuation_factorization_main_result
      (coordinate_ring_height_one_result monomial_instance.resultant_jacobian_embedding monomial_instance.height_one_valuation_membership_2 monomial_instance.is_valuation_subring) psi_eval_dense_set_cover_map kahler_differential_expansion
      (implication_chain_10_result monomial_instance.differentials chain) (implication_chain_11_instance valuation_ring_evaluation) (valuation_factorization_implies_level_weight_formula valuation_factorization_main_result))
    diagram_relation_equivalence_proof
    (main_result_transfer_constants_condition (point_config_coefficient_descent exists_finite_dimensional_transcendence_basis (span_cotangent_ideal monomial_instance.parameters homogeneous_dehomogenization)
      (definition_condition_holds psi_eval_dense_set_cover_map domination_and_quotient_derivations homogeneous_dehomogenization) map_add_hom_poly) subfield_adjoin_construction homogeneous_evaluation)
    finite_places_and_valuations

theorem transcendence_equivalence_under_nonempty (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (h : Nonempty (auxiliary_polynomial_system_height_bound_transcendence L K)) :
    no_good_reduction_for_closed L K ↔ schneider_transcendence_height.no_valuation_bound_exists L K := (field_pair_property_characterization_proof L K h).1

theorem adjoin_singleton_property (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (t u x y : K)
    (h : valuation_bound_main_theorem.lifting_property_submodule_rank_annihilator L t u x y) : has_good_reduction_invariant (IntermediateField.adjoin L {t}) := by
  refine transcendental_adjoin_condition_proof L K t (h.2.1.transcendental 0) fun O hO => valuation_bound_main_theorem.valuation_bound_sextic_main K O t u 1 x y 1 ?_
    (Or.inr one_ne_zero) (Or.inr (Or.inr one_ne_zero)) h.2.2
  have h₁ := (O.valuation_le_one_iff _).2 (hO 6)
  have h₂ := (O.valuation_le_one_iff _).2 (hO 6⁻¹)
  have h₃ : O.valuation (algebraMap L K 6) ≠ 0 := (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 (by norm_num))
  rw [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 h₃)] at h₂
  simpa only [map_ofNat] using le_antisymm h₁ h₂

end bounded_height_framework.height_valuation_transfer
