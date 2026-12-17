module
public import Proofs.witt_vector_divisibility_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.approximation_teichmuller.composite_hypothesis_structure_bivariate_transcendence_valuation
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module diophantine_approximation_height_bounds bounded_height_framework.height_bound_implications.shift_invariance_bounds bounded_height_framework.V.number_field_p_adic_transfer
open bounded_height_framework.V (ring_hom_from_pq)

theorem main_implication_chain_consequence_diophantine_approximation_main_4 : main_implication_chain_diophantine_approximation_main_4 := by
  intro hSA h_param_20 h_intro_23 h_intro_65 d N n k a a' κ E hn
  obtain ⟨c₀, hc₀⟩ := hSA d N n k a a' κ E hn
  refine ⟨c₀, fun G => ?_⟩
  obtain ⟨k₀, hk₀⟩ := hc₀ G
  refine ⟨k₀, fun k' hk' γ α β σ μ _ _ _ _ den num e u mon τ γ' t s witness_x F _ _ c x p _ ϕ H_product_rule total_coeff_degree h_nat_degree_bound hrange hτ hs
    h_forall_b_y h0 hj h_ideal_membership_3 => ?_⟩
  have h_sum_elim_eq_2 : (fun q : (β ⊕ Bool ⊕ μ × μ) × Fin d => eval₂ ((WittVector.map C).comp (ϕ q.2))
      (fun l => teichm_ller_lift p (fun _ : variable_index_type_number_field_p_adic_transfer α β μ × Fin d => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (l, q.2))
      (constraint_polynomial_system_number_field_p_adic_transfer (specialize c den) (fun l => specialize c (num l)) e u a E mon q.1)) =
      fun q => eval₂ (WittVector.map C)
        (fun l => teichm_ller_lift p (fun _ : variable_index_type_number_field_p_adic_transfer α β μ × Fin d => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (l, q.2))
        (constraint_polynomial_system_number_field_p_adic_transfer (specialize (ϕ q.2 ∘ c) den) (fun l => specialize (ϕ q.2 ∘ c) (num l)) e u a E mon q.1) := by
    funext q
    rw [← MvPolynomial.eval₂_map, h_intro_23.1, h_intro_23.2, funext fun l => h_intro_23.2 _ _ _ _ (ϕ q.2) c (num l)]
  rw [h_sum_elim_eq_2] at h_ideal_membership_3
  obtain ⟨i, hi⟩ := hk₀ k' hk' p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) α β σ μ (fun i => specialize (ϕ i ∘ c) den)
    (fun i l => specialize (ϕ i ∘ c) (num l)) e u mon τ γ' t s witness_x total_coeff_degree h_nat_degree_bound hrange hτ hs h_forall_b_y h0 hj
    (fun q => ϕ q.2 (x q.1)) h_ideal_membership_3
  by_contra product_rule_arg
  refine h_param_20 F d p ϕ _ H_product_rule product_rule_arg i ?_
  rw [map_mul, map_mul, map_mul, RingHom.map_det, ← h_intro_65]
  exact hi

end bounded_height_framework.diophantine_approximation_bounds.approximation_teichmuller.composite_hypothesis_structure_bivariate_transcendence_valuation
