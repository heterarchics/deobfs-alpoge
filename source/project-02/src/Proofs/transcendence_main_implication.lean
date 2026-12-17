import Proofs.bounded_complexity_encoding
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding
open MvPolynomial V.extended_scheme_height_properties computable_polynomial_axioms_and_schanuel Encodable bounded_complexity_encoding

theorem main_result_transcendence_main_implications : implication_chain_e_transcendence_main_implications := by
  intro T S C
  obtain ⟨integral_span_base_change, h_proximity, has_deriv_g⟩ := S.list
  obtain ⟨N, cN, hN⟩ := negation_preservation C
  obtain ⟨Z, int_to_complex_embedding_multivariate_system_framework, morphism_evaluation_at_points⟩ := zero_set_computable T
  obtain ⟨A, combined_param, hA⟩ := list_of_lists_to_single T
  obtain ⟨U, param_bound_2, hU⟩ := exists_computable_universal_decoder T
  obtain ⟨diophantine_bounded_span, h_growth_bound_21, g_le_n⟩ := S.prog _ _ N cN
  obtain ⟨gl_int, gl_int_property, h_gl_int_membership⟩ := S.prog _ _ Z int_to_complex_embedding_multivariate_system_framework
  obtain ⟨transfer_structure_congruence, h_congruence_3, h_ga_le_as⟩ := S.prog _ _ A combined_param
  obtain ⟨g_subgroup_of_units, subgroup_result, hGU⟩ := S.prog _ _ U param_bound_2
  have join_span_pair_torus_invariant : admissible_growth fun b : ℕ => gl_int (integral_span_base_change (b + (integral_span_base_change (b * b + b) + 2) ^ 2)) := by fun_prop
  have trans_basis_subset : admissible_growth fun b : ℕ => g_subgroup_of_units ((b + integral_span_base_change ((b + 2) ^ 2 + 1) + 1) ^ 2) := by fun_prop
  have A_component : admissible_growth fun b : ℕ => transfer_structure_congruence (integral_span_base_change b) := by fun_prop
  refine ⟨fun b => encode ([[(false, [])]] : List signed_nat_list) + gl_int (integral_span_base_change (b + (integral_span_base_change (b * b + b) + 2) ^ 2)) + diophantine_bounded_span b +
    transfer_structure_congruence (integral_span_base_change b) + g_subgroup_of_units ((b + integral_span_base_change ((b + 2) ^ 2 + 1) + 1) ^ 2),
    ((((admissible_growth.const _).add join_span_pair_torus_invariant).add h_growth_bound_21).add A_component).add trans_basis_subset, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact fun V p b => bounded_complexity_encoding.bounded_complexity_transcendence_main_implications.mono (trivial_list_bounded_complexity V p) (by omega)
  · exact fun V p b hp => bounded_complexity_encoding.bounded_complexity_transcendence_main_implications.mono (polynomial_zero_set_bounded_complexity T has_deriv_g morphism_evaluation_at_points h_gl_int_membership V p b hp) (by omega)
  · exact fun V R b h => bounded_complexity_encoding.bounded_complexity_transcendence_main_implications.mono (negation_bounded_complexity hN g_le_n V R b h) (by omega)
  · exact fun V J _ R b left_kernel_of_one_minus_eps h => bounded_complexity_encoding.bounded_complexity_transcendence_main_implications.mono (universal_quantifier_bounded_complexity hA h_ga_le_as has_deriv_g V J R b left_kernel_of_one_minus_eps h) (by omega)
  · exact fun V W R b h => bounded_complexity_encoding.bounded_complexity_transcendence_main_implications.mono (sum_type_bounded_complexity S hU hGU has_deriv_g V W R b h) (by omega)
  · intro V R e b h he
    obtain ⟨E, hE, hR⟩ := reindex_bounded_complexity S hU hGU has_deriv_g V R e b h he
    exact ⟨E, hE.trans (by omega), hR⟩

end bounded_height_framework.algebraic_independence_bounding
