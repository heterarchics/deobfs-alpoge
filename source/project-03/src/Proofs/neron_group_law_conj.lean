import Proofs.spec_frobenius_torsion

namespace bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems

theorem main_conjunction_under_many_hypotheses (invertible_matrix_little_o_inverse : derivation_dual_number_hom) (padic_embedding_into_complex : padic_valuation_subring_and_galois_automorphisms) (inj : injectivity_from_fraction_ring_neron_group_law_main_theorems_3) (con : twist_data)
    (loc : valuation_ring_maximal_ideal_property) (card_le_pow_self : valuation_aeval_commutes) (energy_functional : implication_galois_valuation_to_character) (h_tot : frobenius_fixed_element_decomposition) (lower_bound_on_true_count : implication_integrality_to_character_bound)
    (sigma_is_unit : implication_galois_valuation_to_construction_neron_group_law_main_theorems_3) (tan : trivial_square_zero_spec) (equidistribution_property_main_result : main_alternative) (cur : trichotomy_implies_torsion_dichotomy) (power_series_ideal_generation_graded_ideal_power_series_valuatio : main_implication_b_neron_group_law_main_theorems) (lifting_ring_hom_adic_complete : Lift)
    (symmetric_complement_splitting : matrix_equivalence) (gen : main_implication_c_neron_group_law_main_theorems) (lan : lift_preserves_height_bound) (red : reduction_implication_chain) (property_S_holds_variant : main_implication_f_neron_group_law_main_theorems)
    (bas : ring_hom_group_scheme_pullback_iso) (tor : main_implication_g) (h_pair_zmod_function : open_immersion_frobenius_transfer_neron_group_law_main_theorems_3) (fib : multi_hypothesis_frobenius_finiteness) (law : pullback_iso_implies_necronomicon_group_law)
    (poincare_series_poincare_series_automorphic_3 : finite_fiber_locally_quasi_finite) (top : five_hypothesis_chain_to_locally_quasi_finite) (h_pullback_unique : pullback_iso_implies_unique_group_law) : good_neron_implies_property ∧ base_change_over_spec :=
  have p := power_series_ideal_generation_graded_ideal_power_series_valuatio invertible_matrix_little_o_inverse tan (cur equidistribution_property_main_result)
  ⟨top bas p (fib p (property_S_holds_variant (lower_bound_on_true_count card_le_pow_self (energy_functional con loc) h_tot) (sigma_is_unit con loc) (cur equidistribution_property_main_result) symmetric_complement_splitting (lan padic_embedding_into_complex lifting_ring_hom_adic_complete (gen invertible_matrix_little_o_inverse inj)) (red lifting_ring_hom_adic_complete))
    (tor bas) h_pair_zmod_function) (law bas) poincare_series_poincare_series_automorphic_3, h_pullback_unique bas⟩

end bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems
