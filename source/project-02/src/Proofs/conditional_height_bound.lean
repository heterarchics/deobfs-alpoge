module
public import Proofs.aeval_ring_hom_valuation
public import Proofs.galois_valuation_approximation_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
open NumberField Module MvPolynomial bounded_height_framework.V.algebraic_independence_bounding


open galois_valuation_approximation_2 in
theorem step_conditional_full_bound_derivation_height_main_3 : galois_valuation_approximation_2 := by
  intro hAC hIS G G' left_kernel_of_one_minus_eps hT hRS abs_fp_eq_fp h_holomorphic_inv galois_equivariance S g θ hS K₀ _ _ _ _ Z orthogonal_pair_l ζ T₀ morphism_evaluation_at_points h_mem_z_2 Ω C _ _ _ _ _ _ _ _ _ _ _ _ _ P o ξ Γ
  classical
  obtain ⟨q, hqb, h_q_bound, pred_trace⟩ :=
    main_approximation_existence_galois_valuation_approximation_3 hAC hIS left_kernel_of_one_minus_eps hT hRS abs_fp_eq_fp h_holomorphic_inv S g θ hS K₀ Z orthogonal_pair_l ζ T₀ morphism_evaluation_at_points h_mem_z_2 Ω C P o ξ Γ
  have fiber_product_construction : id ≤ G := fun x => g_dominates_identity_bounded_complexity_framework left_kernel_of_one_minus_eps.1 x
  have hg3 : g ≤ G^[3] g := Function.monotone_iterate_of_id_le fiber_product_construction (Nat.zero_le 3) g
  obtain ⟨N, s, Y_sum_component, hN, hs, hcov⟩ :=
    galois_equivariance S (G^[3] g) θ (relation_monotone_in_degree_degree_monotonicity_and_splitting hg3 hS) K₀ Z orthogonal_pair_l ζ T₀ (pred_monotone_in_g hg3 morphism_evaluation_at_points) h_mem_z_2 q hqb h_q_bound
  have h4 : G (G^[3] g) = G^[4] g := (Function.iterate_succ_apply' G 3 g).symm
  let J : Finset (Fin N) := Finset.univ.filter fun j =>
    ∀ τ, ∃ x, (P - S.const Ω (S.base_tag_true τ (s j))).compatibility_condition_extension_data_boundedness x ∧ x orthogonal_pair_l = 1 ∧ aeval x q ≠ 0
  have hJt := fun j : J => pred_trace (s j) (Y_sum_component j) (hs j).1 (fun l => h4 ▸ (hs j).2 l) (Finset.mem_filter.1 j.2).2
  choose n o' y hn cont_diff_composed hy hyS h_approx_growth h_key_input using hJt
  let e := J.equivFin
  refine ⟨J.card, fun i => n (e.symm i), fun i => o' (e.symm i), fun i => y (e.symm i), ?_,
    fun i => ⟨hn _, cont_diff_composed _, hy _, hyS _, h_approx_growth _⟩, fun O hE h_ball_exists => ?_⟩
  · exact (Finset.card_le_univ J).trans ((Fintype.card_fin N).le.trans (hN.trans (h4 ▸ iterate_bound_under_domination left_kernel_of_one_minus_eps (by have := iterate_triple_bound left_kernel_of_one_minus_eps.1 g; omega))))
  · obtain ⟨j, hj⟩ := valuation_ring_covering_with_integral_point S P ξ Γ.map_6 O hE h_ball_exists s orthogonal_pair_l q hcov
    have witness_exists_2 : j ∈ J := Finset.mem_filter.2 ⟨Finset.mem_univ _, fun τ => by
      obtain ⟨x, h1, h2, h3, -⟩ := hj τ
      exact ⟨x, h1, h2, h3⟩⟩
    refine ⟨e ⟨j, witness_exists_2⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact h_key_input ⟨j, witness_exists_2⟩ O hE hj

end valuation_height_bounds_3.derivation_height_main
