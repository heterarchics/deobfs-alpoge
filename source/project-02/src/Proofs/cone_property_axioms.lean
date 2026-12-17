import Proofs.valuation_subring_classification
import Proofs.noetherian_fg_implication
import Proofs.norm_continuity_characters
import Proofs.integral_opaque_property
import Proofs.transcendental_extension_bounds
import Proofs.valuation_nonunit_membership
import Proofs.finrank_span_dim
import Proofs.box_twist_order_chain
import Proofs.lattice_index_adjustment
import Proofs.hermite_minimum_norm
import Proofs.spec_integral_lift
import Proofs.generic_stalk_map
import Proofs.character_sum_energy
import Proofs.flat_module_intersection
import Proofs.integrality_opaque_result
import Proofs.derivation_frame_lift
import Proofs.separability_local_decomposition
import Proofs.opaque_chain_implication
import Proofs.scaled_subalgebra_membership
import Proofs.pushout_field_embedding
import Proofs.structural_implication_chain
import Proofs.scheme_height_properties_2
import Proofs.alternating_map_determinant_span

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties

theorem last_active_index (k : main_prop_structure) : extended_structure_prop_extended_scheme_height_properties :=
  have int := lift_preserves_integral_alias k
  have lipschitz_polynomial_coincidence_result := main_result_193 k int
  have block_to_move_alt := integral_implies_opaque_property_two k int
  have h_val_range := valuation_nonunit_range k
  have sec := three_hypotheses_to_opaque_result k valuation_ring_finite_place h_val_range
  have energy_vector := scheme_property_prop_a1 k sec (derivation_frame_lift k) (prop_implication_chain k.theorem_placeholder)
  have ind := matrix_valuation_submodule valuation_ring_finite_place
  have reduction_map_adjoin_preserved := order_prop_10_implication_chain k (hermite_height_bounds k.theorem_placeholder) (main_result_prop_g_instance k.theorem_placeholder)
  have deriv_result := main_result_88 k int lipschitz_polynomial_coincidence_result block_to_move_alt sec
  ⟨k, trivial_eq k valuation_ring_finite_place, place_degree_determinant valuation_ring_finite_place reduction_map_adjoin_preserved (opaque_single_implication_theorem k),
    adelic_product_formula_minkowski_bound valuation_ring_finite_place energy_vector (main_implication_chain_result k h_val_range (flat_intersection_main k.theorem_placeholder valuation_ring_finite_place) sec) ind reduction_map_adjoin_preserved hermite_minimum_norms (opaque_single_implication_theorem k), deriv_result, energy_vector, ind,
    main_wedge_prop_result valuation_ring_finite_place ind, reduction_map_adjoin_preserved, hermite_minimum_norms, stalk_map_generic_point_factorization k.theorem_placeholder, main_result_241 k, extended_chain_to_opaque_conclusion k int lipschitz_polynomial_coincidence_result block_to_move_alt sec energy_vector deriv_result⟩

theorem cone_property_2_good_section_axioms (k : main_prop_structure) : good_section_axioms := (last_active_index k).cone_property_2_good_section_axioms

theorem cone_property_3_height_comparison_axioms (k : main_prop_structure) : height_comparison_axioms := corollary_or_secondary_result (last_active_index k)

theorem cone_property_4_height_inequality_with_log_term (k : main_prop_structure) : height_inequality_with_log_term := transcendental_extension_counting (last_active_index k)

theorem cone_property_5_genus_rank_formula (k : main_prop_structure) : genus_rank_formula := genus_rank_formula_from_extended_structure (last_active_index k)

end bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
