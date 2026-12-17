import Proofs.witt_poly_coefficient

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices

theorem chained_implication_witt_vector_valuation_filtration_3 : main_construction_statement_witt_vector_valuation_filtration_3_2 → frobenius_ghost_teichmuller → witt_vector_coeff_sigma_weight → coefficients_in_submodule_criterion →
    evaluation_in_ideal_product → main_theorem_chain_three_ax_hth := by
  intro hG destructured_hyp h_intro_var_8 h_main_hypothesis_8 hSE sl_condition h_local_bound_2 g_not_in_ideal p _ m Γ θ B T d c K S ι κ η _ _ _ _ _ _ _ Q x ν w 𝔅 I k
    hΓ d_pow_d_pos hB hQ h_witt_matrix h_deformation h_last_component_16 hidx h_const_apply
  obtain ⟨G, h1, h2, h3, h4⟩ := hG h_local_bound_2 p m Γ θ d K S ι κ Q x 𝔅 I k hΓ hQ h_last_component_16 hidx
  rw [h1 ν]
  refine hSE sl_condition p m c d K S ι κ η ν w 𝔅 k G h_deformation ?_ h4
  refine h_main_hypothesis_8 h_intro_var_8 g_not_in_ideal p m B d K _ ι (mv_poly_coeff_submodule 𝔅) G d_pow_d_pos hB h3 ?_
  intro a ha e he
  rw [h2 a] at he
  refine destructured_hyp p m B T K _ ι κ Q (valuation_ring_structure.map C x) (witt_matrix_generic p m S ι κ) a k I ha h_witt_matrix h_const_apply e ?_
  rw [MvPolynomial.mem_support_iff]
  intro h0
  exact he (h0 ▸ (mv_poly_coeff_submodule 𝔅).zero_mem)

end bounded_height_framework_2.witt_vector_valuation_filtration
