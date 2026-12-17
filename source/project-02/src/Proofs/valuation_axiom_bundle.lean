import Proofs.reduced_basis_valuation

namespace bounded_height_framework.reduced_basis_valuation

theorem combined_axioms_bundle_from_s_and_c (s : master_proof_structure) (c : conjecture_bundle_reduced_basis_valuation) : combined_axioms_bundle := by
  have h_extending_reduced_basis : exists_extending_reduced_basis := s.sub
  have reduced_basis_det : reduced_basis_det_valuation := s.h_det_valuation
  have h_drop_difference : drop_difference_via_scaling := s.common h_extending_reduced_basis reduced_basis_det
  have h_reduced_basis : reduced_basis_join := s.inter h_drop_difference
  have reduced_basis_linear : reduced_basis_map_linear := s.prop_a_implies_e_3 h_extending_reduced_basis
  have drop_submodule_bound_2 : drop_submodule_bound := s.prop_a_b_c_e_f_2 h_extending_reduced_basis reduced_basis_det h_drop_difference reduced_basis_linear
  have h_drop_lower_bound : drop_lower_bound_via_dual := s.prop_b_c_g_2 reduced_basis_det h_drop_difference
  have galois_extension_exists : existence_of_galois_extension := s.level
  have automorphism_filter : automorphism_maps_filter_point := s.move
  have integral_basis_exists : exists_integral_basis_for_prime := s.extend c galois_extension_exists
  have h_restriction : dedekind_domain_and_basis_surjection := s.restr c integral_basis_exists
  have valuation_attains : valuation_attains_integer_multiples := s.pair_AD_satisfies c h_restriction
  have h_reduced_basis_val : approximation_by_base_field_reduced_basis_valuation := s.residue c h_restriction
  have h_automorphism_equiv : neighborhood_implies_automorphism_equivalence := s.conj c galois_extension_exists h_restriction
  have h_filter_closure : filter_closure_under_intersection := s.both c galois_extension_exists h_restriction valuation_attains
  have h_product_cauchy : product_of_fast_cauchy_sequences := s.map₂ galois_extension_exists h_filter_closure
  have h_filter_complement : filter_complement_of_relation := s.off c h_restriction valuation_attains
  have finite_cover : filter_finite_cover := s.finite c galois_extension_exists h_restriction
  have h_divisor_mass : divisor_mass_property := s.integral_axioms_2 c galois_extension_exists h_restriction valuation_attains finite_cover h_filter_complement
  have h_divisor_sum : divisor_sum_formula := s.sum c h_restriction valuation_attains h_filter_complement h_divisor_mass
  have h_valuation_id : frame_element_valuation_identity := s.frame c h_restriction valuation_attains
  have h_valuation_nonneg : valuation_nonneg_and_zero_on_unit := s.product c galois_extension_exists h_restriction valuation_attains h_divisor_mass h_divisor_sum
  have inv_valuation : automorphism_invariant_valuation := s.inv c galois_extension_exists h_restriction valuation_attains automorphism_filter h_automorphism_equiv finite_cover h_divisor_mass h_divisor_sum
  have h_ramification_data : ramification_tame_data := s.chain_from_atTop_convergence c galois_extension_exists h_restriction valuation_attains h_automorphism_equiv
  have h_valuation_lattice : valuation_lattice_structure_implication := by
    intro Ω V V' _ _ _ _ _ b
    exact ⟨h_extending_reduced_basis Ω V b, reduced_basis_det Ω V b, h_drop_difference Ω V b, h_reduced_basis Ω V b, reduced_basis_linear Ω V V' b, drop_submodule_bound_2 Ω V b,
      h_drop_lower_bound Ω V b⟩
  have h_integral_val_implication : integral_valuation_structure_implication := by
    intro L Ω _ _ _ t hb
    exact { integral_axioms_2 := h_divisor_mass L Ω t hb, map₂ := h_product_cauchy L Ω t hb, both := h_filter_closure L Ω t hb, off := h_filter_complement L Ω t hb
            finite := finite_cover L Ω t hb, product := h_valuation_nonneg L Ω t hb, move := automorphism_filter L Ω t hb
            conj := h_automorphism_equiv L Ω t hb, inv := inv_valuation L Ω t hb, residue := h_reduced_basis_val L Ω t hb
            pair_AD_satisfies := valuation_attains L Ω t hb, level := galois_extension_exists L Ω t hb, chain_from_atTop_convergence := h_ramification_data L Ω t hb
            nonempty_extension_existence_valuation_ideal_multiplicative_properties := fun N => by
              obtain ⟨hc, π, hπ⟩ := h_restriction L Ω t hb N
              exact ⟨hc, π, hπ.1, hπ.2.1, hπ.2.2, h_divisor_sum L Ω t hb N π hπ, h_valuation_id L Ω t hb N π hπ⟩ }
  have norm_downward_closed_2 : norm_downward_closed := s.h_reduced_basis_prop h_valuation_lattice h_integral_val_implication
  have h_norm_on_span : norm_on_span_of_independent := s.reduced_basis_proof h_valuation_lattice h_integral_val_implication norm_downward_closed_2
  have norm_on_submodule : norm_on_cyclic_submodule := s.reduced_basis_prop h_valuation_lattice h_integral_val_implication norm_downward_closed_2 h_norm_on_span
  have h_norm_bounded : norm_difference_is_bounded := s.prop_reduced_basis_2 h_valuation_lattice h_integral_val_implication h_norm_on_span
  have height_product_reduced : height_of_product_reduced_basis_valuation := s.dProd h_valuation_lattice h_integral_val_implication h_norm_on_span
  have h_norm_linear : norm_under_linear_map := s.prop_reduced_basis h_valuation_lattice h_integral_val_implication norm_downward_closed_2 h_norm_on_span h_norm_bounded
  have subadditivity_result : subadditivity_under_linear_map := s.reduced_basis_prop_2 h_valuation_lattice h_integral_val_implication norm_downward_closed_2 h_norm_on_span h_norm_linear
  have h_height_ineq : height_modular_inequality_reduced_basis_valuation := s.h_reduced_basis_prop_2 h_valuation_lattice h_integral_val_implication norm_downward_closed_2 h_norm_on_span height_product_reduced h_norm_linear subadditivity_result
  have height_attainment_2 : height_attainment_via_admissible_norm := s.prop_o_reduced_basis h_valuation_lattice h_integral_val_implication norm_downward_closed_2 h_norm_on_span norm_on_submodule
  have h_coeff_repr : lattice_coefficient_representation := s.h_valuation_integral_to_conclusion h_valuation_lattice h_integral_val_implication
  have h_rank_bound_2 : rank_bound_via_lattice := s.six_hyp_imply_conclusion h_valuation_lattice h_integral_val_implication c norm_downward_closed_2 h_norm_on_span h_coeff_repr
  have h_good_basis : existence_of_good_lattice_reduced_basis_valuation := s.good_lattice_existence h_valuation_lattice h_integral_val_implication norm_downward_closed_2 h_norm_on_span h_coeff_repr
  have density_gap : uniform_density_gap := s.uniform_density_gap_2 h_valuation_lattice h_integral_val_implication c norm_downward_closed_2 h_norm_on_span norm_on_submodule
  have h_density_dim_two : density_dim_two := s.nine_implies_conclusion h_valuation_lattice h_integral_val_implication c norm_downward_closed_2 h_norm_on_span norm_on_submodule h_good_basis density_gap
  have density_min_vectors : density_of_minimal_vectors := s.height_attainment h_valuation_lattice h_integral_val_implication norm_downward_closed_2 h_norm_on_span norm_on_submodule h_norm_linear height_attainment_2 h_height_ineq h_density_dim_two
  have h_bilinear_bound_2 : height_bilinear_map_bound := s.ker_to_kahler_tensor h_valuation_lattice h_integral_val_implication norm_downward_closed_2 h_norm_on_span norm_on_submodule h_norm_linear subadditivity_result height_attainment_2 density_min_vectors
  refine ⟨h_valuation_lattice, h_integral_val_implication, ?_⟩
  intro L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _
  exact ⟨norm_downward_closed_2 L Ω t hb V V' V'', h_norm_on_span L Ω t hb V V' V'', norm_on_submodule L Ω t hb V V' V'',
    h_norm_bounded L Ω t hb V V' V'', h_norm_linear L Ω t hb V V' V'', subadditivity_result L Ω t hb V V' V'',
    h_height_ineq L Ω t hb V V' V'', height_product_reduced L Ω t hb V V' V'', density_min_vectors L Ω t hb V V' V'',
    height_attainment_2 L Ω t hb V V' V'', h_bilinear_bound_2 L Ω t hb V V' V'', h_coeff_repr L Ω t hb V V' V'',
    h_rank_bound_2 L Ω t hb V V' V''⟩

end bounded_height_framework.reduced_basis_valuation
