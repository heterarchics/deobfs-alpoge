module
public import Proofs.height_approximation_data
public import Proofs.perturbation_eval_bound
public import Proofs.cone_pair_construction

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Cone additive_combinatorics_sieve.sequence_construction_and_weighted_identities additive_combinatorics_sieve.measurable_bounded_integrals

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (automorphic_data_structure_automorphic_equivariance_bounds : zeta_measure_structure D)

theorem main_estimate_convolution_bound {t lam e nat_le_mul_class : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0} (h : hypothesis_bundle_sequence_construction_and_weighted_identities t lam e nat_le_mul_class k i₀ n om)
    {convolution_arg_2 convolution_arg : saturation_set → ZMod (p ^ n)} (h_box_reduction : proper_analytic_action_data (pair_height_add convolution_arg_2 convolution_arg)) {N' : Finset (OnePoint (ZMod p))} {ε₁ δ : ℝ}
    (T : height_pair_approximation_data automorphic_data_structure_automorphic_equivariance_bounds n convolution_arg_2 convolution_arg t lam e k om N' ε₁ δ) {N : Finset (OnePoint (ZMod p))} (hN : N.card = k)
    (hNN : Disjoint N N') (L L' : OnePoint (ZMod p) → saturation_set → ZMod (p ^ n))
    (hF : ∀ v ∈ N, cone_relation convolution_arg_2 convolution_arg v (L v) (L' v)) (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, exists_coloring_stabilizer_probabilistic_independence_bounds_3 (y v))
    (B : OnePoint (ZMod p) → partition_block) (z : OnePoint (ZMod p) → W.M.F) {η : ℝ} (hη : 0 ≤ η) (hη₁ : η ≤ 1)
    (hz : ∀ v ∈ N, dist (z v) (t.toNNReal • (((mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (om_plus_one_truncated om n) (L v) ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om (L' v)) ⊞₂ y v) ⊞₂
      (langlands_T_sequence_bounds.coefficient_true_branch e).toNNReal • (B v).neg_2 W)) ≤ t * η)
    {M : ℝ} (hM : 1 ≤ M) (hMb : inner_product_of_Z_up p n (composition_measurable_bounded_integrals t lam e om) (composition_measurable_bounded_integrals t lam e om) + inner_product_of_Z_up p n (base_error_term e om) (base_error_term e om) ≤ M)
    (hε₀ : 0 ≤ ε₁) (hε₁ : ε₁ ≤ 1) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ ε₁) :
    dist ((cone_element_from_finset N z).box_sum_over_finite_set (proportional_entries_from (K := positive_valuation_set p) p ((0 : ZMod p) : OnePoint (ZMod p)))) (lam.toNNReal • cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n (composition_measurable_bounded_integrals t lam e om) (base_error_term e om) convolution_arg_2 convolution_arg ((0 : ZMod p) : OnePoint (ZMod p))) ^ 2 ≤
      2 * (p_adic_norm_formula (cone_element_from_finset N z) ^ 2 - lam ^ 2 * (inner_product_of_Z_up p n (composition_measurable_bounded_integrals t lam e om) (composition_measurable_bounded_integrals t lam e om) +
        inner_product_of_Z_up p n (base_error_term e om) (base_error_term e om))) + 40 * lam ^ 2 * M * (η + ε₁) := by
  classical
  set R := proportional_entries_from (K := positive_valuation_set p) p with hR
  set G := inner_product_of_Z_up p n (composition_measurable_bounded_integrals t lam e om) (composition_measurable_bounded_integrals t lam e om) + inner_product_of_Z_up p n (base_error_term e om) (base_error_term e om) with hG
  set graded_alg_hom_iterated := lift_sum_formula p n (composition_measurable_bounded_integrals t lam e om) + lift_sum_formula p n (base_error_term e om) with hmb
  set coefficient_true_branch := langlands_T_sequence_bounds.coefficient_true_branch e with h_log_height_bound_2
  have ht : 0 < t := h.good_state_pos
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast h.k_pos
  have is_homogeneous_2 : 0 < lam := by rw [h.log_sum_expansion]; positivity
  have h_coefficient_nonneg : 0 ≤ coefficient_true_branch := by rw [h_log_height_bound_2, langlands_T_sequence_bounds.coefficient_true_branch]; linarith [h.chain_edge_lengths_positive]
  have coeff_one_eq : coefficient_true_branch ≤ 1 := by rw [h_log_height_bound_2, langlands_T_sequence_bounds.coefficient_true_branch]; linarith [h.degree_bound_under_map_over_morphism]
  have hT : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal _ ht.le
  have hL : ((lam.toNNReal : ℝ≥0) : ℝ) = lam := Real.coe_toNNReal _ is_homogeneous_2.le
  have height_product_bound : ((coefficient_true_branch.toNNReal : ℝ≥0) : ℝ) = coefficient_true_branch := Real.coe_toNNReal _ h_coefficient_nonneg
  obtain ⟨poly_sum_expr, hsY⟩ := for_composite_functions h
  set x0 := cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n (composition_measurable_bounded_integrals t lam e om) (base_error_term e om) convolution_arg_2 convolution_arg ((0 : ZMod p) : OnePoint (ZMod p)) with hx0
  have hnb : p_adic_norm_formula x0 ^ 2 = G := Cone.step_function_structure_matrix_step_filtration_foundations.norm_squared_formula_cone_pair_construction_and_distance automorphic_data_structure_automorphic_equivariance_bounds poly_sum_expr hsY h_box_reduction _
  have h_min_spec : 0 ≤ G := hnb ▸ sq_nonneg _
  set s := √G with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsG : s ^ 2 = G := Real.sq_sqrt h_min_spec
  have hnx : p_adic_norm_formula x0 = s := by
    rw [hs, ← hnb, Real.sqrt_sq (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _)]
  have b_mem_m : s ≤ M := by
    have h1 : s ≤ √M := Real.sqrt_le_sqrt hMb
    have h2 : √M ≤ M := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    linarith
  have hinv : ∀ u, Function.invFun R (R u) = u := fun u => Function.leftInverse_invFun R.injective u
  have hcard : (N.map R).card = k := by rw [Finset.card_map, hN]
  have extended_node_to_base : ∀ u ∈ N, ∀ v : OnePoint (positive_valuation_set p),
      martingale_type_via_monotone_linear_growth.derivation_image v (t.toNNReal • (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (om_plus_one_truncated om n) (L u) ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om (L' u))) T.b.η -
          t * coefficient_true_branch * (graded_alg_hom_iterated + δ) ≤
        martingale_type_via_monotone_linear_growth.derivation_image v (t.toNNReal • (((mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (om_plus_one_truncated om n) (L u) ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om (L' u)) ⊞₂ y u) ⊞₂
          coefficient_true_branch.toNNReal • (B u).neg_2 W)) T.b.η := by
    intro u hu v
    have hpos := T.b.pos (y u) (hy u hu)
    have hneg := T.b.neg (B u)
    rw [normed_smul_metric_space.box_equivariant t.toNNReal ((mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (om_plus_one_truncated om n) (L u) ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om (L' u)) ⊞₂ y u),
      normed_smul_metric_space.box_equivariant t.toNNReal (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (om_plus_one_truncated om n) (L u) ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om (L' u)) (y u)]
    have e1 := martingale_type_via_monotone_linear_growth.height_subadditivity_limit T.b.η v
      (t.toNNReal • (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (om_plus_one_truncated om n) (L u) ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om (L' u)) ⊞₂ t.toNNReal • y u)
      (t.toNNReal • coefficient_true_branch.toNNReal • (B u).neg_2 W)
    have e2 := martingale_type_via_monotone_linear_growth.height_subadditivity_limit T.b.η v
      (t.toNNReal • (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (om_plus_one_truncated om n) (L u) ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om (L' u))) (t.toNNReal • y u)
    rw [martingale_type_via_monotone_linear_growth.principal_smul_compat, normed_smul_metric_space.inner_smul_left_nnreal, hT] at e2
    rw [martingale_type_via_monotone_linear_growth.principal_smul_compat, martingale_type_via_monotone_linear_growth.principal_smul_compat, normed_smul_metric_space.inner_smul_left_nnreal, normed_smul_metric_space.inner_smul_left_nnreal, hT, height_product_bound] at e1
    have h1 : 0 ≤ t * fin_sum_inclusion (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ (y u)) T.b.η := mul_nonneg ht.le hpos
    have h2 : t * coefficient_true_branch * (-lift_sum_formula p n (composition_measurable_bounded_integrals t lam e om) - lift_sum_formula p n (base_error_term e om) - δ) ≤
        t * coefficient_true_branch * fin_sum_inclusion (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ ((B u).neg_2 W)) T.b.η :=
      mul_le_mul_of_nonneg_left hneg (mul_nonneg ht.le h_coefficient_nonneg)
    rw [hmb]
    linarith
  set scaled_ker_projection : OnePoint (ZMod p) → W.M.F := fun u => t.toNNReal • (((mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (om_plus_one_truncated om n) (L u) ⊞₂
    mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om (L' u)) ⊞₂ y u) ⊞₂ coefficient_true_branch.toNNReal • (B u).neg_2 W) with almost_every
  have fiber_weight_sum := T.h_disjoint_card_bound N hNN hN L L' hF
  have hsum : ∑ v ∈ N.map R, martingale_type_via_monotone_linear_growth.derivation_image v (t.toNNReal • (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (om_plus_one_truncated om n) (L (Function.invFun R v)) ⊞₂
        mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om (L' (Function.invFun R v)))) T.b.η - ∑ _v ∈ N.map R, t * coefficient_true_branch * (graded_alg_hom_iterated + δ) ≤
      ∑ v ∈ N.map R, martingale_type_via_monotone_linear_growth.derivation_image v (scaled_ker_projection (Function.invFun R v)) T.b.η := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v boolean_component_weight => ?_
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 boolean_component_weight
    rw [hinv]
    exact extended_node_to_base u hu _
  rw [Finset.sum_const, hcard, nsmul_eq_mul] at hsum
  have theorem_implies : (k : ℝ) * (t * coefficient_true_branch * (graded_alg_hom_iterated + δ)) = lam * coefficient_true_branch * (graded_alg_hom_iterated + δ) := by rw [h.log_sum_expansion]; ring
  have total_coeff_degree : lam * (G - ε₁ - coefficient_true_branch * δ) ≤ martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration (N.map R) (fun v => scaled_ker_projection (Function.invFun R v)) T.b.η := by
    unfold martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration at fiber_weight_sum ⊢
    rw [← h_log_height_bound_2, ← hmb] at fiber_weight_sum
    linarith
  set ξ := lam.toNNReal • T.b.η with h_xi_def
  have hξ : ξ.martingale_integrable := T.b.property_2.smul _
  have hfb : dist (T.b.η.box_sum_over_finite_set (R ((0 : ZMod p) : OnePoint (ZMod p)))) x0 ≤ ε₁ := T.b.h_support_dist _
  have n_mul_bound : p_adic_norm_formula T.b.η ≤ s + ε₁ := by
    rw [← martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3 T.b.η (R ((0 : ZMod p) : OnePoint (ZMod p))), ← hnx]
    simp only [normed_smul_metric_space.p_adic_norm_formula]
    linarith [dist_triangle (T.b.η.box_sum_over_finite_set (R ((0 : ZMod p) : OnePoint (ZMod p)))) x0 0]
  have squared_norm_bound : p_adic_norm_formula ξ ≤ lam * (s + ε₁) := by
    rw [h_xi_def, normed_smul_metric_space.norm_smul_nnreal, hL]
    exact mul_le_mul_of_nonneg_left n_mul_bound is_homogeneous_2.le
  have hx : dist (ξ.box_sum_over_finite_set (R ((0 : ZMod p) : OnePoint (ZMod p)))) (lam.toNNReal • x0) ≤ lam * ε₁ := by
    rw [h_xi_def, martingale_type_via_monotone_linear_growth.smul_eq_filtration_winding_number_lattice, normed_smul_metric_space.dist_smul_nnreal, hL]
    exact mul_le_mul_of_nonneg_left hfb is_homogeneous_2.le
  have hD : lam ^ 2 * (G - ε₁ - coefficient_true_branch * δ) ≤ martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration (N.map R) (fun v => scaled_ker_projection (Function.invFun R v)) ξ := by
    rw [h_xi_def, martingale_type_via_monotone_linear_growth.energy_smul, hL]
    have := mul_le_mul_of_nonneg_left total_coeff_degree is_homogeneous_2.le
    calc lam ^ 2 * (G - ε₁ - coefficient_true_branch * δ) = lam * (lam * (G - ε₁ - coefficient_true_branch * δ)) := by ring
      _ ≤ _ := this
  have hn : p_adic_norm_formula ξ ^ 2 ≤ lam ^ 2 * (G - ε₁ - coefficient_true_branch * δ) + lam ^ 2 * (2 * ε₁ * s + ε₁ ^ 2 + ε₁ + coefficient_true_branch * δ) := by
    have h1 : p_adic_norm_formula ξ ^ 2 ≤ (lam * (s + ε₁)) ^ 2 := pow_le_pow_left₀ (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _) squared_norm_bound 2
    have h2 : (lam * (s + ε₁)) ^ 2 = lam ^ 2 * (G - ε₁ - coefficient_true_branch * δ) + lam ^ 2 * (2 * ε₁ * s + ε₁ ^ 2 + ε₁ + coefficient_true_branch * δ) := by
      rw [← hsG]; ring
    linarith
  have z_decomposition : ∀ v ∈ N.map R, dist (z (Function.invFun R v)) (scaled_ker_projection (Function.invFun R v)) ≤ t * η := by
    intro v boolean_component_weight
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 boolean_component_weight
    rw [hinv]
    exact hz u hu
  have key := perturbation_bound_for_evaluation p (N.map R) (fun v => z (Function.invFun R v)) (fun v => scaled_ker_projection (Function.invFun R v)) hξ
    (R ((0 : ZMod p) : OnePoint (ZMod p))) (lam.toNNReal • x0) hD hn z_decomposition hx
  rw [Cone.cone_element_from_finset, ← hR, limit_component_identity]
  rw [hcard] at key
  have h4 : (k : ℝ) * (t * η) * p_adic_norm_formula ξ ≤ lam * η * (lam * (s + ε₁)) := by
    rw [show (k : ℝ) * (t * η) = lam * η by rw [h.log_sum_expansion]; ring]
    exact mul_le_mul_of_nonneg_left squared_norm_bound (mul_nonneg is_homogeneous_2.le hη)
  have hb1 : coefficient_true_branch * δ ≤ ε₁ := by
    have := mul_le_mul_of_nonneg_right coeff_one_eq hδ₀
    linarith
  have hb2 : ε₁ * s ≤ ε₁ * M := mul_le_mul_of_nonneg_left b_mem_m hε₀
  have h_growth_bound_12 : ε₁ ^ 2 ≤ ε₁ := by rw [_root_.sq]; exact mul_le_of_le_one_left hε₀ hε₁
  have h_vanishing_lift : η * s ≤ η * M := mul_le_mul_of_nonneg_left b_mem_m hη
  have w_lower_bound : η * ε₁ ≤ η := mul_le_of_le_one_right hη hε₁
  have h_last_component_21 : ε₁ ≤ M * ε₁ := le_mul_of_one_le_left hε₀ hM
  have growth_bound_3 : η ≤ M * η := le_mul_of_one_le_left hη hM
  have commutator_in_r : 4 * ε₁ + 4 * (coefficient_true_branch * δ) + 4 * (ε₁ * s) + 4 * ε₁ ^ 2 + 4 * (η * s) + 4 * (η * ε₁) ≤
      40 * M * (η + ε₁) := by linarith
  have hfin := mul_le_mul_of_nonneg_left commutator_in_r (sq_nonneg lam)
  linarith

end additive_combinatorics_sieve
