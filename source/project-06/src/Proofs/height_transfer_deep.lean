import Proofs.germ_extension_height_bounds_2

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem.germ_extension_height_bounds.germ_extension_and_height_bounds
open MvPolynomial NumberField Module Matrix bounded_height_framework.V.height_bound_roth_theorem

theorem deep_nested_hypotheses_derive_height_transfer (dim : germ_card_bound) (coord : germ_linear_independence) (basis : germ_extension_property) (ext : germ_morphism_compatibility)
    (val : aeval_commutes_with_ring_hom_germ_extension_and_height_bounds) (filtration_shift_parameters : height_sum_bound) (ready : total_cost_bound) (lift : germ_extension_auxiliary) (level : germ_pullback_auxiliary)
    (short : germ_wronskian_bound) (zero_and_unit_vectors : matrix_submatrix_approximation) (reindex : correction_function_identities) (mono : approximation_threshold_monotone_germ_extension_and_height_bounds) (structural_bounds_of_valid_instance : parameter_inequality_chain_germ_extension_and_height_bounds) :
    derives_height_transfer_from_hypotheses := by
  intro hreg group_morphism_eq_of_hom_eq h_nonzero_conductor hph hra hll hfb hpr F σ _ _ _ a β X L r J 𝒢 𝒢' ε c ξ hcard h_intro_hypothesis_2 hT hc hsurj h_tau_3 halg
  obtain ⟨hs, hγ⟩ := dim ℚ 𝒢 σ (finrank ℚ F) a c hcard hT
  have hd : 0 < finrank ℚ F := Module.finrank_pos
  have ha : 1 ≤ a := by omega
  have hX : 2 ≤ X := h_intro_hypothesis_2.2.2.2.1
  have a_jl_decomposition : iterate_Q a β ≤ L := h_intro_hypothesis_2.2.1
  obtain ⟨m, hm, -⟩ := h_intro_hypothesis_2.2.2.2.2
  obtain ⟨left_kernel_of_one_minus_eps, log_bound_2, hΛ⟩ := structural_bounds_of_valid_instance h_nonzero_conductor a β X L m (finrank ℚ F) J ha (by omega) hX a_jl_decomposition hm
  obtain ⟨h_ready_result, h_ready_result_2⟩ := ready hreg h_nonzero_conductor 𝒢 a β X L J hs h_intro_hypothesis_2
  obtain ⟨N, τ, hτ, hU, hli, hlifts⟩ := lift hll hra hreg group_morphism_eq_of_hom_eq coord basis F σ a β X L r 𝒢 𝒢' ε c ξ hX hs hγ
    h_ready_result hT (fun k => (hc k).1) hsurj h_tau_3 halg
  obtain ⟨h_snd_eq_zero, h_filtration_shift, complex_sign_to_zmod2, hrows⟩ := level hreg filtration_shift_parameters ext val F σ a β X L N J 𝒢 𝒢' ε c τ hph left_kernel_of_one_minus_eps hs hγ a_jl_decomposition
    h_ready_result_2 hc hτ hU hli
  obtain ⟨e₀, det_bound_divisibility, hball⟩ := short hreg hfb 𝒢 a β X L N J _ ha hs h_intro_hypothesis_2 h_snd_eq_zero h_filtration_shift
  obtain ⟨e, h_reindex_result, he⟩ := reindex F 𝒢.s 𝒢'.s (σ ⊕ Fin r) ε.e (𝒢'.row_at_label 𝒢'.D ξ) e₀ ⟨ε.e.injective, hsurj⟩ det_bound_divisibility
  refine ⟨e, h_reindex_result, fun s I => ?_⟩
  obtain ⟨I₀, hI⟩ := he s I
  have hM : 2 ≤ X ^ size (L + threshold_power (iterate_Q a β) 1 + threshold_power (iterate_Q a β) 6) :=
    hX.trans (Nat.le_self_pow (by unfold size; positivity) X)
  obtain ⟨N', hN', nonvanishing_log_representation, degree_bound_eq_2⟩ := zero_and_unit_vectors hpr F 𝒢' (σ ⊕ Fin r) 𝒢.s N (iterate_Q a β) _ _ ξ _ (𝒢'.D ∘ ε.e) _ _ e₀ hM
    hlifts (fun l => ⟨(h_snd_eq_zero.1.2 l).2, complex_sign_to_zmod2 l⟩) hrows hball s I₀
  refine ⟨N', hN', nonvanishing_log_representation.trans log_bound_2, ?_⟩
  rw [hI]
  exact mono F s (σ ⊕ Fin r) N' _ _ _ _ hΛ degree_bound_eq_2

end bounded_height_framework.V.height_bound_roth_theorem.germ_extension_height_bounds.germ_extension_and_height_bounds
