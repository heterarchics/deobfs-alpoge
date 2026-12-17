import Proofs.adic_linear_independence

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.hypothesis_bundle_cocycle_weight_difference.witt_vector_frobenius_product
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.algebraic_number_theory_minkowski

theorem theorem_main (hF : p_adic_linear_independence_prop) (hL : witt_coefficient_valuation_product) : main_lifting_existence_algebraic_number_theory_minkowski := by
  intro p _ ι _ _ dep
  obtain ⟨c, hc⟩ := exists_additive_polynomial_for_witt (p := p)
  obtain ⟨π, hπ, h_liminf_bound⟩ := hF p dep c hc
  refine ⟨π, product_expansion_from_integer_weights p dep c (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), witt_product_over_depth dep c (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), hπ, h_liminf_bound, ?_⟩
  intro A _ _ D t ht h_k_g_snd
  obtain ⟨ϱ, ν, hl, pred_trace⟩ := hL p dep (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) c hc A D t ht h_k_g_snd
  exact ⟨ϱ, ν, hl, fun x y hxy => pred_trace x y hxy⟩

end bounded_height_framework.algebraic_number_theory_minkowski.hypothesis_bundle_cocycle_weight_difference.witt_vector_frobenius_product
