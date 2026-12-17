import Proofs.weight_bound_inductive_step

noncomputable section
namespace bounded_height_framework.A
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system

theorem membership_monotone_in_gamma_weight_bound_inductive_estimates {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {ω : ι → ℝ} {γ γ' : ℝ}
    {Q : computable_with_exp_bound K dep} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) (h : γ ≤ γ') : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' :=
  fun _ ha => le_trans (hQ ha) h

theorem p_adic_approximation_existence_weight_bound_inductive_estimates (h_param_ineq : parameter_inequality_chain_weight_bound_inductive_estimates) (hR : frobenius_coefficient_identities) (witt_vector_rename : witt_vector_map_rename_properties) (h_eval_factor : evaluation_factorization_weight_bound_inductive_estimates) (remainder_containment : remainder_submodule_containment)
    (hS1 : main_inequality_hypothesis_weight_bound_inductive_estimates) (l_pos : bivariate_poly_degree_swap) (hSt : inductive_step_hypothesis_weight_bound_inductive_estimates) (algebraic_input : iterate_bound_property) (h_module_ext : inductive_closure_property_weight_bound_inductive_estimates_3) (finite_prod_swap : finite_prod_pow_erase_swap) : main_theorem_statement_height_bound_monomial_system_2 := by
  intro s l m κ d r k hC hd hr hl hk p _ hp τ hτ
  obtain ⟨h1, h2, -⟩ := h_param_ineq s l m κ d r hd hr
  obtain ⟨h, δ, h0, hh, hδ, h_analytic_at_8⟩ := hC p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (r ^ 2) (by omega) (by omega)
  refine ⟨delta_plus_sum_over_finite_set d κ δ, monodromy_exponent_alias d κ, ?_⟩
  rw [← finite_prod_swap (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r κ δ h]
  exact h_module_ext p d r m k (threshold_k d r s l m κ / 2) τ (indicator_nnreal_module_map_teichmuller d r s l m κ τ) (degree_sequence d s l m κ)
    (fun j => map_stab p (constant_ring_dimension_map d r m) _ (factored_polynomial (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r h κ δ j)) hd (by omega)
    (hS1 h_param_ineq hR witt_vector_rename h_eval_factor remainder_containment s l m κ d r k hd hr hl hk p hp h δ h0 hh hδ h_analytic_at_8 τ hτ)
    (fun j hj => hSt hR witt_vector_rename l_pos s l m κ d r k hd hr hl hk p hp h δ h0 hh hδ j hj)
    (fun j hj1 hj2 => ⟨membership_monotone_in_gamma_weight_bound_inductive_estimates (algebraic_input s l m κ d r hd hr p h δ hh hδ τ hτ j hj1 hj2).1 (by exact_mod_cast hk),
      (algebraic_input s l m κ d r hd hr p h δ hh hδ τ hτ j hj1 hj2).2⟩)

end bounded_height_framework.A
