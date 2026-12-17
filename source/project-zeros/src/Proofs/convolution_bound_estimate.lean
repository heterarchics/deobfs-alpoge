module
public import Proofs.height_approximation_data
public import Proofs.perturbation_eval_bound
public import Proofs.pair_cone_evaluation_properties

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Cone additive_combinatorics_sieve.sequence_construction_and_weighted_identities additive_combinatorics_sieve.measurable_bounded_integrals

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (good_points_density : zeta_measure_structure D)

theorem main_estimate_convolution_bound {t lam e index_type_sum_product : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0} (h : hypothesis_bundle_sequence_construction_and_weighted_identities t lam e index_type_sum_product k i₀ n om)
    {convolution_arg_2 convolution_arg : product_finite_type → ZMod (p ^ n)} (h_box_reduction : uniform_random_variable (shifted_pair convolution_arg_2 convolution_arg)) {N' : Finset (OnePoint (ZMod p))} {ε₁ δ : ℝ}
    (T : height_pair_approximation_data good_points_density n convolution_arg_2 convolution_arg t lam e k om N' ε₁ δ) {N : Finset (OnePoint (ZMod p))} (hN : N.card = k)
    (hNN : Disjoint N N') (L L' : OnePoint (ZMod p) → product_finite_type → ZMod (p ^ n))
    (hF : ∀ v ∈ N, cone_relation convolution_arg_2 convolution_arg v (L v) (L' v)) (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, exists_coloring_stabilizer_probabilistic_independence_bounds_3 (y v))
    (B : OnePoint (ZMod p) → partition_block) (z : OnePoint (ZMod p) → W.M.F) {η : ℝ} (hη : 0 ≤ η) (hη₁ : η ≤ 1)
    (hz : ∀ v ∈ N, dist (z v) (t.toNNReal • (((mollifier_function_construction good_points_density n (om_plus_one_truncated om n) (L v) ⊞₂ mollifier_function_construction good_points_density n om (L' v)) ⊞₂ y v) ⊞₂
      (langlands_T_sequence_bounds.sigma_r_V e).toNNReal • (B v).tag_negate W)) ≤ t * η)
    {M : ℝ} (hM : 1 ≤ M) (hMb : cross_sum_p_adic p n (composition_measurable_bounded_integrals t lam e om) (composition_measurable_bounded_integrals t lam e om) + cross_sum_p_adic p n (base_error_term e om) (base_error_term e om) ≤ M)
    (hε₀ : 0 ≤ ε₁) (hε₁ : ε₁ ≤ 1) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ ε₁) :
    dist ((cone_element_from_finset N z).support_pair (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p ((0 : ZMod p) : OnePoint (ZMod p)))) (lam.toNNReal • cone_construction_cone_evaluation_decomposition_2 good_points_density n (composition_measurable_bounded_integrals t lam e om) (base_error_term e om) convolution_arg_2 convolution_arg ((0 : ZMod p) : OnePoint (ZMod p))) ^ 2 ≤
      2 * (norm_from_origin (cone_element_from_finset N z) ^ 2 - lam ^ 2 * (cross_sum_p_adic p n (composition_measurable_bounded_integrals t lam e om) (composition_measurable_bounded_integrals t lam e om) +
        cross_sum_p_adic p n (base_error_term e om) (base_error_term e om))) + 40 * lam ^ 2 * M * (η + ε₁) := by
  classical
  set R := onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p with hR
  set G := cross_sum_p_adic p n (composition_measurable_bounded_integrals t lam e om) (composition_measurable_bounded_integrals t lam e om) + cross_sum_p_adic p n (base_error_term e om) (base_error_term e om) with hG
  set reduction_maps_element_into_image := top_val p n (composition_measurable_bounded_integrals t lam e om) + top_val p n (base_error_term e om) with hmb
  set sigma_r_V := langlands_T_sequence_bounds.sigma_r_V e with h_log_height_bound
  have ht : 0 < t := h.good_regime_t_positive
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast h.k_pos
  have is_homogeneous : 0 < lam := by rw [h.log_sum_expansion]; positivity
  have h_coefficient_nonneg : 0 ≤ sigma_r_V := by rw [h_log_height_bound, langlands_T_sequence_bounds.sigma_r_V]; linarith [h.chain_edge_lengths_positive]
  have coeff_one_eq : sigma_r_V ≤ 1 := by rw [h_log_height_bound, langlands_T_sequence_bounds.sigma_r_V]; linarith [h.linear_log_cubic_bound]
  have hT : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal _ ht.le
  have hL : ((lam.toNNReal : ℝ≥0) : ℝ) = lam := Real.coe_toNNReal _ is_homogeneous.le
  have height_product_bound : ((sigma_r_V.toNNReal : ℝ≥0) : ℝ) = sigma_r_V := Real.coe_toNNReal _ h_coefficient_nonneg
  obtain ⟨poly_sum_expr, hsY⟩ := for_composite_functions h
  set x0 := cone_construction_cone_evaluation_decomposition_2 good_points_density n (composition_measurable_bounded_integrals t lam e om) (base_error_term e om) convolution_arg_2 convolution_arg ((0 : ZMod p) : OnePoint (ZMod p)) with hx0
  have hnb : norm_from_origin x0 ^ 2 = G := Cone.step_function_structure_matrix_step_filtration_foundations.norm_squared_formula_cone_pair_construction_and_distance good_points_density poly_sum_expr hsY h_box_reduction _
  have h_min_spec : 0 ≤ G := hnb ▸ sq_nonneg _
  set s := √G with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsG : s ^ 2 = G := Real.sq_sqrt h_min_spec
  have hnx : norm_from_origin x0 = s := by
    rw [hs, ← hnb, Real.sqrt_sq (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _)]
  have b_mem_m : s ≤ M := by
    have h1 : s ≤ √M := Real.sqrt_le_sqrt hMb
    have h2 : √M ≤ M := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    linarith
  have hinv : ∀ u, Function.invFun R (R u) = u := fun u => Function.leftInverse_invFun R.injective u
  have hcard : (N.map R).card = k := by rw [Finset.card_map, hN]
  have extended_node_to_base : ∀ u ∈ N, ∀ v : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p),
      martingale_type_via_monotone_linear_growth.lipschitz_extension v (t.toNNReal • (mollifier_function_construction good_points_density n (om_plus_one_truncated om n) (L u) ⊞₂ mollifier_function_construction good_points_density n om (L' u))) T.b.η -
          t * sigma_r_V * (reduction_maps_element_into_image + δ) ≤
        martingale_type_via_monotone_linear_growth.lipschitz_extension v (t.toNNReal • (((mollifier_function_construction good_points_density n (om_plus_one_truncated om n) (L u) ⊞₂ mollifier_function_construction good_points_density n om (L' u)) ⊞₂ y u) ⊞₂
          sigma_r_V.toNNReal • (B u).tag_negate W)) T.b.η := by
    intro u hu v
    have hpos := T.b.pos (y u) (hy u hu)
    have hneg := T.b.neg (B u)
    rw [normed_smul_metric_space.smul_dist_add t.toNNReal ((mollifier_function_construction good_points_density n (om_plus_one_truncated om n) (L u) ⊞₂ mollifier_function_construction good_points_density n om (L' u)) ⊞₂ y u),
      normed_smul_metric_space.smul_dist_add t.toNNReal (mollifier_function_construction good_points_density n (om_plus_one_truncated om n) (L u) ⊞₂ mollifier_function_construction good_points_density n om (L' u)) (y u)]
    have e1 := martingale_type_via_monotone_linear_growth.height_subadditivity_limit T.b.η v
      (t.toNNReal • (mollifier_function_construction good_points_density n (om_plus_one_truncated om n) (L u) ⊞₂ mollifier_function_construction good_points_density n om (L' u)) ⊞₂ t.toNNReal • y u)
      (t.toNNReal • sigma_r_V.toNNReal • (B u).tag_negate W)
    have e2 := martingale_type_via_monotone_linear_growth.height_subadditivity_limit T.b.η v
      (t.toNNReal • (mollifier_function_construction good_points_density n (om_plus_one_truncated om n) (L u) ⊞₂ mollifier_function_construction good_points_density n om (L' u))) (t.toNNReal • y u)
    rw [martingale_type_via_monotone_linear_growth.principal_smul_compat, normed_smul_metric_space.inner_smul_left_nnreal, hT] at e2
    rw [martingale_type_via_monotone_linear_growth.principal_smul_compat, martingale_type_via_monotone_linear_growth.principal_smul_compat, normed_smul_metric_space.inner_smul_left_nnreal, normed_smul_metric_space.inner_smul_left_nnreal, hT, height_product_bound] at e1
    have h1 : 0 ≤ t * inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ (y u)) T.b.η := mul_nonneg ht.le hpos
    have h2 : t * sigma_r_V * (-top_val p n (composition_measurable_bounded_integrals t lam e om) - top_val p n (base_error_term e om) - δ) ≤
        t * sigma_r_V * inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ ((B u).tag_negate W)) T.b.η :=
      mul_le_mul_of_nonneg_left hneg (mul_nonneg ht.le h_coefficient_nonneg)
    rw [hmb]
    linarith
  set approximation_step_frobenius_approximation_convergence : OnePoint (ZMod p) → W.M.F := fun u => t.toNNReal • (((mollifier_function_construction good_points_density n (om_plus_one_truncated om n) (L u) ⊞₂
    mollifier_function_construction good_points_density n om (L' u)) ⊞₂ y u) ⊞₂ sigma_r_V.toNNReal • (B u).tag_negate W) with almost_every
  have fiber_weight_sum := T.h_disjoint_card_bound N hNN hN L L' hF
  have hsum : ∑ v ∈ N.map R, martingale_type_via_monotone_linear_growth.lipschitz_extension v (t.toNNReal • (mollifier_function_construction good_points_density n (om_plus_one_truncated om n) (L (Function.invFun R v)) ⊞₂
        mollifier_function_construction good_points_density n om (L' (Function.invFun R v)))) T.b.η - ∑ _v ∈ N.map R, t * sigma_r_V * (reduction_maps_element_into_image + δ) ≤
      ∑ v ∈ N.map R, martingale_type_via_monotone_linear_growth.lipschitz_extension v (approximation_step_frobenius_approximation_convergence (Function.invFun R v)) T.b.η := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v boolean_component_weight => ?_
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 boolean_component_weight
    rw [hinv]
    exact extended_node_to_base u hu _
  rw [Finset.sum_const, hcard, nsmul_eq_mul] at hsum
  have theorem_implies : (k : ℝ) * (t * sigma_r_V * (reduction_maps_element_into_image + δ)) = lam * sigma_r_V * (reduction_maps_element_into_image + δ) := by rw [h.log_sum_expansion]; ring
  have total_coeff_degree : lam * (G - ε₁ - sigma_r_V * δ) ≤ martingale_type_via_monotone_linear_growth.divisibility_relation (N.map R) (fun v => approximation_step_frobenius_approximation_convergence (Function.invFun R v)) T.b.η := by
    unfold martingale_type_via_monotone_linear_growth.divisibility_relation at fiber_weight_sum ⊢
    rw [← h_log_height_bound, ← hmb] at fiber_weight_sum
    linarith
  set ξ := lam.toNNReal • T.b.η with h_xi_def
  have hξ : ξ.martingale_integrable := T.b.property_2.smul _
  have hfb : dist (T.b.η.support_pair (R ((0 : ZMod p) : OnePoint (ZMod p)))) x0 ≤ ε₁ := T.b.h_support_dist _
  have n_mul_bound : norm_from_origin T.b.η ≤ s + ε₁ := by
    rw [← martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3 T.b.η (R ((0 : ZMod p) : OnePoint (ZMod p))), ← hnx]
    simp only [normed_smul_metric_space.norm_from_origin]
    linarith [dist_triangle (T.b.η.support_pair (R ((0 : ZMod p) : OnePoint (ZMod p)))) x0 0]
  have squared_norm_bound_2 : norm_from_origin ξ ≤ lam * (s + ε₁) := by
    rw [h_xi_def, normed_smul_metric_space.norm_smul_nnreal, hL]
    exact mul_le_mul_of_nonneg_left n_mul_bound is_homogeneous.le
  have hx : dist (ξ.support_pair (R ((0 : ZMod p) : OnePoint (ZMod p)))) (lam.toNNReal • x0) ≤ lam * ε₁ := by
    rw [h_xi_def, martingale_type_via_monotone_linear_growth.smul_eq_filtration_winding_number_lattice, normed_smul_metric_space.dist_smul_nnreal, hL]
    exact mul_le_mul_of_nonneg_left hfb is_homogeneous.le
  have hD : lam ^ 2 * (G - ε₁ - sigma_r_V * δ) ≤ martingale_type_via_monotone_linear_growth.divisibility_relation (N.map R) (fun v => approximation_step_frobenius_approximation_convergence (Function.invFun R v)) ξ := by
    rw [h_xi_def, martingale_type_via_monotone_linear_growth.energy_smul, hL]
    have := mul_le_mul_of_nonneg_left total_coeff_degree is_homogeneous.le
    calc lam ^ 2 * (G - ε₁ - sigma_r_V * δ) = lam * (lam * (G - ε₁ - sigma_r_V * δ)) := by ring
      _ ≤ _ := this
  have hn : norm_from_origin ξ ^ 2 ≤ lam ^ 2 * (G - ε₁ - sigma_r_V * δ) + lam ^ 2 * (2 * ε₁ * s + ε₁ ^ 2 + ε₁ + sigma_r_V * δ) := by
    have h1 : norm_from_origin ξ ^ 2 ≤ (lam * (s + ε₁)) ^ 2 := pow_le_pow_left₀ (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _) squared_norm_bound_2 2
    have h2 : (lam * (s + ε₁)) ^ 2 = lam ^ 2 * (G - ε₁ - sigma_r_V * δ) + lam ^ 2 * (2 * ε₁ * s + ε₁ ^ 2 + ε₁ + sigma_r_V * δ) := by
      rw [← hsG]; ring
    linarith
  have z_decomposition : ∀ v ∈ N.map R, dist (z (Function.invFun R v)) (approximation_step_frobenius_approximation_convergence (Function.invFun R v)) ≤ t * η := by
    intro v boolean_component_weight
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 boolean_component_weight
    rw [hinv]
    exact hz u hu
  have key := perturbation_bound_for_evaluation p (N.map R) (fun v => z (Function.invFun R v)) (fun v => approximation_step_frobenius_approximation_convergence (Function.invFun R v)) hξ
    (R ((0 : ZMod p) : OnePoint (ZMod p))) (lam.toNNReal • x0) hD hn z_decomposition hx
  rw [Cone.cone_element_from_finset, ← hR, limit_component_identity]
  rw [hcard] at key
  have h4 : (k : ℝ) * (t * η) * norm_from_origin ξ ≤ lam * η * (lam * (s + ε₁)) := by
    rw [show (k : ℝ) * (t * η) = lam * η by rw [h.log_sum_expansion]; ring]
    exact mul_le_mul_of_nonneg_left squared_norm_bound_2 (mul_nonneg is_homogeneous.le hη)
  have hb1 : sigma_r_V * δ ≤ ε₁ := by
    have := mul_le_mul_of_nonneg_right coeff_one_eq hδ₀
    linarith
  have hb2 : ε₁ * s ≤ ε₁ * M := mul_le_mul_of_nonneg_left b_mem_m hε₀
  have h_growth_bound_13 : ε₁ ^ 2 ≤ ε₁ := by rw [_root_.sq]; exact mul_le_of_le_one_left hε₀ hε₁
  have h_vanishing_lift : η * s ≤ η * M := mul_le_mul_of_nonneg_left b_mem_m hη
  have w_lower_bound : η * ε₁ ≤ η := mul_le_of_le_one_right hη hε₁
  have h_last_component_35 : ε₁ ≤ M * ε₁ := le_mul_of_one_le_left hε₀ hM
  have growth_bound_2 : η ≤ M * η := le_mul_of_one_le_left hη hM
  have commutator_in_r : 4 * ε₁ + 4 * (sigma_r_V * δ) + 4 * (ε₁ * s) + 4 * ε₁ ^ 2 + 4 * (η * s) + 4 * (η * ε₁) ≤
      40 * M * (η + ε₁) := by linarith
  have hfin := mul_le_mul_of_nonneg_left commutator_in_r (sq_nonneg lam)
  linarith

end additive_combinatorics_sieve
