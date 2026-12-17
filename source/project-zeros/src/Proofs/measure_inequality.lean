module
public import Proofs.group_action_fiber_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.difference_operator_inequalities
open additive_combinatorics_sieve.Cone entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Cone.cone_convolution_energy

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : product_finite_type → ZMod (p ^ n)}


theorem main_measure_inequality (hW : prime_interval_and_condition_prop) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ open_interval_one_to_p p) {lo hi : ℝ}
    (hlo : 0 < lo) (h_ideal_factor : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : uniform_random_variable (shifted_pair E₁ E₂))
    {v : OnePoint (ZMod p)} (boolean_component_weight : v ∉ N) {L L' : product_finite_type → ZMod (p ^ n)} (hF : cone_relation E₁ E₂ v L L') {t : ℝ≥0}
    (ht : (t : ℝ) ≤ hi) :
    t * integral_single p (combined_subspace U) * (m + 1 - 3 * (N.card : ℝ)⁻¹ - (2 * m + 1) * (1 - lo / hi)) ≤
      martingale_type_via_monotone_linear_growth.lipschitz_extension (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) (t • mollifier_function_construction S n (truncate_at_j n (U.indicator 1)) L) (cone_normalized_average S n N U m E₁ E₂) := by
  classical
  rcases eq_or_ne t 0 with rfl | height_of_finite_family_nonneg
  · simp [martingale_type_via_monotone_linear_growth.eval_at_zero_is_zero_evaluation_continuity_lipschitz]
  have h_t_pos : (0 : ℝ) < t := by exact_mod_cast pos_iff_ne_zero.mpr height_of_finite_family_nonneg
  have hhi : 0 < hi := h_t_pos.trans_le ht
  set ξ := cone_normalized_average S n N U m E₁ E₂ with h_xi_def
  set ε : ℝ := (N.card : ℝ)⁻¹ with set_eps
  set ℓ := integral_single p (combined_subspace U) with h_lift_sum
  set κ := inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U) with kappa_def
  have valuation_bound_submodule_2 : (0 : ℝ) < N.card := by exact_mod_cast (show 0 < N.card by omega)
  have hε0 : 0 < ε := inv_pos.mpr valuation_bound_submodule_2
  have epsilon_minus_one_mem : (N.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ N.card by omega))
  have hgm : Measurable (combined_subspace U) := (measurable_real_toNNReal).indicator hU
  have h_valuation_bound : ∀ μ, (combined_subspace U μ : ℝ) ≤ hi := fun μ => by
    by_cases hμ : μ ∈ U
    · simp only [combined_subspace, Set.indicator_of_mem hμ, Real.coe_toNNReal']
      exact max_le (h_ideal_factor hμ).2 hhi.le
    · simp [combined_subspace, Set.indicator_of_notMem hμ, hhi.le]
  have hgb : ∃ B : ℝ≥0, ∀ μ, combined_subspace U μ ≤ B := ⟨hi.toNNReal, fun μ => by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hhi.le]; exact h_valuation_bound μ⟩
  have integer_primitive : measurable_bdd_above_on_Ico p (combined_subspace U) := by
    have h := (bounded_lift_in_cone (p := p) hgm hgb).1
    rwa [projection_idempotent_on_subset hUI] at h
  have h_growth : ∀ μ, lo * (combined_subspace U μ : ℝ) ≤ (combined_subspace U μ : ℝ) * combined_subspace U μ := fun μ => by
    by_cases hμ : μ ∈ U
    · have h1 : (combined_subspace U μ : ℝ) = μ := by
        simp only [combined_subspace, Set.indicator_of_mem hμ, Real.coe_toNNReal']
        exact max_eq_left (hlo.le.trans (h_ideal_factor hμ).1)
      rw [h1]
      exact mul_le_mul_of_nonneg_right (h_ideal_factor hμ).1 (hlo.le.trans (h_ideal_factor hμ).1)
    · simp [combined_subspace, Set.indicator_of_notMem hμ]
  have h_kappa_le_2 : κ ≤ hi * ℓ := by
    rw [kappa_def, h_lift_sum]
    unfold inner_product_module_map_teichmuller integral_single
    rw [← integral_const_mul]
    exact integral_mono (rep_mul_integrable integer_primitive integer_primitive) ((cone_function_integrable integer_primitive).const_mul hi) fun μ =>
      mul_le_mul_of_nonneg_right (h_valuation_bound μ) (NNReal.coe_nonneg _)
  have h_kappa_mul_lo : lo * ℓ ≤ κ := by
    rw [kappa_def, h_lift_sum]
    unfold inner_product_module_map_teichmuller integral_single
    rw [← integral_const_mul]
    exact integral_mono ((cone_function_integrable integer_primitive).const_mul lo) (rep_mul_integrable integer_primitive integer_primitive) h_growth
  have nonneg_l : 0 ≤ ℓ := by
    rw [h_lift_sum]
    unfold integral_single
    exact integral_nonneg fun μ => NNReal.coe_nonneg _
  set θ : ℝ≥0 := t / hi.toNNReal with h_theta_def
  have coe_to_nnreal_eq : (hi.toNNReal : ℝ) = hi := Real.coe_toNNReal _ hhi.le
  have h_theta_eq : (θ : ℝ) = t / hi := by rw [h_theta_def, NNReal.coe_div, coe_to_nnreal_eq]
  have h_obtained_9 : (θ : ℝ) * hi = t := by rw [h_theta_eq]; field_simp
  have h_theta_le_bound_2 : θ ≤ 1 := by
    have h : (θ : ℝ) ≤ 1 := by rw [h_theta_eq, div_le_one hhi]; exact ht
    exact_mod_cast h
  have h_siegel_exists : (0 : ℝ) ≤ θ := θ.2
  have h_mul_ne_zero_2 := cone_lower_shift_is_fejer_kernel_sequence hW hU hUI hm epsilon_minus_one_mem (n := n)
  obtain ⟨I, hI⟩ := hE.1
  have h_reg_cond := cone_relation.indep_pair_uniform hE hF
  have hL' : uniform_random_variable L' := uniform_random_variable.snd h_reg_cond
  have h_sum_elim_eq := both_lines_satisfy_property hF
  have top_val_eq : additive_combinatorics_sieve.Cone.top_val p n (cone_split_remainder U m (N.card : ℝ≥0)⁻¹) = (m + ε) * ℓ := by
    unfold additive_combinatorics_sieve.Cone.top_val
    rw [additive_combinatorics_sieve.measurable_weighted_measure_properties.piecewise_sum_formula_cone_evaluation_decomposition hm _ ℓ (ε * ℓ)]
    · ring
    · intro i
      simp only [cone_split_remainder]
      split_ifs with h1 h2
      · rw [projection_idempotent_on_subset hUI]
      · rw [cone_scaling_idempotent hUI, scalar_mul_commutes_with_operator, set_eps, h_lift_sum]
        push_cast
        ring
      · rw [at_zero_is_zero_cone_convolution_energy]
        unfold integral_single
        simp
  set y' := θ • mollifier_function_construction S n (cone_split_remainder U m (N.card : ℝ≥0)⁻¹) L' with h_y_def
  set z := t • mollifier_function_construction S n (truncate_at_j n (U.indicator 1)) L with z_def
  have height_bound_4 : (hi.toNNReal : ℝ) * inner_product_form (kernel_quotient_path_construction W L') y' = t * ((m + ε) * ℓ) := by
    rw [h_y_def, inner_smul_right_normed_cone_structure, cone_inner_product_with_W S h_mul_ne_zero_2 hL', top_val_eq, coe_to_nnreal_eq, ← h_obtained_9]
    ring
  have h_red := cone_squared_norm_identity_cone_evaluation_decomposition S hW hU hUI hm hk hE
  have key : ∀ M : ℕ, 1 ≤ M → θ * norm_from_origin ξ ^ 2 - t * ((m + ε) * ℓ) - norm_from_origin y' * norm_from_origin ξ / √(M : ℝ) ≤
      martingale_type_via_monotone_linear_growth.lipschitz_extension (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) z ξ := by
    intro M hM
    obtain ⟨Z, J, hIJ, h_mem_z, divisibility_prop⟩ := exists_power_r_divisors (Fin M → ZMod (p ^ n)) I
    have h_depends_on_shifted := independent_family_measure.is_implies_depends_on_independent_family_measure_3 divisibility_prop
    have hind : Indep (shifted_pair E₁ E₂) Z := indep_of_disjoint_index_sets hI h_depends_on_shifted hIJ
    have hT : uniform_random_variable (shifted_pair (shifted_pair E₁ E₂) Z) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hE, h_mem_z, hind⟩
    set core_prime_bound := averaged_difference_with_noise S n N U m E₁ E₂ hi.toNNReal Z with h_avg_diff_noise
    have heq := averaged_difference_decomposition S hW hU hUI hm hk hE hi.toNNReal h_mem_z divisibility_prop hI hIJ (N := N)
    have s0 : θ * norm_from_origin ξ ^ 2 ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v)
        (θ • cone_construction_cone_evaluation_decomposition_2 S n (cone_split_complement U m (N.card : ℝ≥0)⁻¹) (cone_split_remainder U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v) core_prime_bound := by
      set u := cone_construction_cone_evaluation_decomposition_2 S n (cone_split_complement U m (N.card : ℝ≥0)⁻¹) (cone_split_remainder U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v with hu_def
      set Φ' : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) → W.M.F := fun w => cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (combined_subspace U)) (truncate_at_j m (combined_subspace U)) E₁ E₂
        (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) w) with diagonalize_cover_result
      have neg_varpi_le_xi : ξ = (N.card : ℝ≥0)⁻¹ • complex_place_gaussian_factor p (N.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p)) Φ' := rfl
      have transition_matrix_existence : (N.card : ℝ≥0) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
      have h2 : 2 ≤ (N.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p)).card := by rw [Finset.card_map]; omega
      have hs : onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v ∉ N.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) := by
        rw [Finset.mem_map' ]; exact boolean_component_weight
      have theta_ne_zero_2 : θ ≠ 0 := by
        intro h0
        have : (θ : ℝ) * hi = 0 := by rw [h0]; simp
        rw [h_obtained_9] at this
        exact height_of_finite_family_nonneg (by exact_mod_cast this)
      have hle : (N.card : ℝ) ≤ ((N.card / θ : ℝ≥0) : ℝ) := by
        rw [NNReal.coe_div]
        exact le_div_self (by positivity) (by positivity) (by exact_mod_cast h_theta_le_bound_2)
      have h_card_bound_40 : ((N.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p)).card : ℝ) - 2 ≤ ((N.card / θ : ℝ≥0) : ℝ) := by
        rw [Finset.card_map]; linarith
      have h0 : (N.card : ℝ≥0) / θ ≠ 0 := div_ne_zero transition_matrix_existence theta_ne_zero_2
      have hct := ratio_bound_for_exterior_point p (N.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p)) Φ' h2 hs ((N.card : ℝ≥0) / θ) h_card_bound_40 h0 core_prime_bound
      have last_component_7 : limit_of_frobenius_twists p (N.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p)) Φ' (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) =
          (N.card : ℝ≥0) • u := cone_average_scaling_identity S hW hU hUI hm hk hE v
      have e1 : ((N.card : ℝ≥0) / θ)⁻¹ • ((N.card : ℝ≥0) • u) = θ • u := by
        rw [smul_smul, inv_div, div_mul_cancel₀ _ transition_matrix_existence]
      rw [last_component_7, e1] at hct
      refine le_trans ?_ hct
      have hb' := cone_measure_is_fejer_kernel_sequence (n := n) hW hU hUI (j := m + 1) (by omega)
      have coroot_commutes_with_other_e := cone_measure_is_fejer_kernel_sequence (n := n) hW hU hUI (j := m) (by omega)
      have hpos : 0 ≤ inner_product_form (cone_normalized_average S n N U m E₁ E₂) (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ (hi.toNNReal • kernel_quotient_path_construction W Z)) := by
        rw [inner_symm_normed_cone_structure]
        have hg := cone_sum_bound_by_norm S hW hU hUI hm hk hE (hi.toNNReal • kernel_quotient_path_construction W Z)
        refine le_trans ?_ hg
        exact mul_nonneg (inv_pos.mpr valuation_bound_submodule_2).le
          (Finset.sum_nonneg fun w _ => nonnegativity_of_scaled_pairing S h_mem_z.1 _ hb' coroot_commutes_with_other_e hE w)
      have height_product_bound_height_invariance_and_dependence := additive_pairing (cone_normalized_average S n N U m E₁ E₂) (cone_normalized_average S n N U m E₁ E₂)
        (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ (hi.toNNReal • kernel_quotient_path_construction W Z))
      rw [norm_sq_eq_sq_norm, ← heq] at height_product_bound_height_invariance_and_dependence
      have ideal_restriction_norm_bound : norm_from_origin ξ ^ 2 ≤ inner_product_form ξ core_prime_bound := by
        have h := height_product_bound_height_invariance_and_dependence
        linarith
      have hip : inner_product_form (complex_place_gaussian_factor p (N.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p)) Φ') core_prime_bound = N.card * inner_product_form ξ core_prime_bound := by
        rw [neg_varpi_le_xi, inner_smul_left_nnreal]
        push_cast
        field_simp
      rw [hip]
      have h_theta_pos_2 : (0 : ℝ) < θ := by exact_mod_cast pos_iff_ne_zero.mpr theta_ne_zero_2
      have hd : (((N.card : ℝ≥0) / θ : ℝ≥0) : ℝ) = (N.card : ℝ) / (θ : ℝ) := by
        rw [NNReal.coe_div]
        norm_cast
      rw [hd, show (N.card : ℝ) * inner_product_form ξ core_prime_bound / ((N.card : ℝ) / (θ : ℝ)) = θ * inner_product_form ξ core_prime_bound by
        field_simp]
      exact mul_le_mul_of_nonneg_left ideal_restriction_norm_bound h_theta_pos_2.le
    have s1 := main_inequality_bound_difference_operator_inequalities_3 S hW hU hUI h_ideal_factor hm hk hE hF h_obtained_9 hT.1
      (fun ω ω' h => h_sum_elim_eq.1 ω ω' (congrArg Prod.fst h)) (fun ω ω' h => h_sum_elim_eq.2 ω ω' (congrArg Prod.fst h)) core_prime_bound
      (averaged_difference_eval_nonneg S hW hU hUI hm hE hi.toNNReal hT)
    have s2 := main_inequality_bound_difference_operator_inequalities_2 S hW hU hUI hlo h_ideal_factor hm hk hE hF t θ hM h_mem_z divisibility_prop hI hIJ
    have main_theorem_chain_2_main_implication_chains := noise_averaged_bound S hW hU hUI hm hk hE boolean_component_weight hF hi.toNNReal t h_mem_z divisibility_prop hI hIJ
    have hdist : dist core_prime_bound (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ (hi.toNNReal • kernel_quotient_path_construction W Z)) ≤ norm_from_origin ξ := by
      rw [h_avg_diff_noise, heq]
      have h := normed_smul_metric_space.op_lipschitz ξ (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ (hi.toNNReal • kernel_quotient_path_construction W Z)) 0 (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ (hi.toNNReal • kernel_quotient_path_construction W Z))
      rw [midpoint_zero_left, dist_self, add_zero] at h
      exact h.trans (le_of_eq rfl)
    have hsq : (0 : ℝ) < √(M : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hM)
    have hd : norm_from_origin y' * dist core_prime_bound (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ (hi.toNNReal • kernel_quotient_path_construction W Z)) / √(M : ℝ) ≤ norm_from_origin y' * norm_from_origin ξ / √(M : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdist (norm_nonneg_normed_cone_structure_3 _)) hsq.le
    rw [← height_bound_4]
    linarith
  have hA : θ * norm_from_origin ξ ^ 2 - t * ((m + ε) * ℓ) ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) z ξ := by
    have valuation_compat_3 : 0 ≤ norm_from_origin y' * norm_from_origin ξ := mul_nonneg (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _)
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨M, hM⟩ := exists_nat_gt ((norm_from_origin y' * norm_from_origin ξ / δ) ^ 2)
    have h := key (M + 1) (by omega)
    have hsq : norm_from_origin y' * norm_from_origin ξ / δ < √(((M + 1 : ℕ)) : ℝ) := by
      rw [Real.lt_sqrt (div_nonneg valuation_compat_3 hδ.le)]
      push_cast
      linarith
    have hs0 : 0 < √(((M + 1 : ℕ)) : ℝ) := lt_of_le_of_lt (div_nonneg valuation_compat_3 hδ.le) hsq
    have h_j_bound_2 : norm_from_origin y' * norm_from_origin ξ / √(((M + 1 : ℕ)) : ℝ) ≤ δ := by
      rw [div_le_iff₀ hs0]
      rw [div_lt_iff₀ hδ] at hsq
      linarith
    linarith
  refine le_trans ?_ hA
  have hn2 : norm_from_origin ξ ^ 2 = (2 * m + 1 - 2 * ε + 2 * ε ^ 2) * κ := h_red
  rw [hn2]
  have h_pigeonhole_input : (t : ℝ) * (lo / hi) * ℓ ≤ θ * κ := by
    have h := mul_le_mul_of_nonneg_left h_kappa_mul_lo h_siegel_exists
    have e : (θ : ℝ) * (lo * ℓ) = t * (lo / hi) * ℓ := by
      rw [h_theta_eq]; field_simp
    linarith
  have theta_kappa_le : (θ : ℝ) * κ ≤ t * ℓ := by
    have h := mul_le_mul_of_nonneg_left h_kappa_le_2 h_siegel_exists
    have e : (θ : ℝ) * (hi * ℓ) = t * ℓ := by
      rw [← h_obtained_9]; ring
    linarith
  have h_nonneg_expression : 0 ≤ κ := (mul_nonneg hlo.le nonneg_l).trans h_kappa_mul_lo
  have f1 : 0 ≤ (2 * (m : ℝ) + 1) * (θ * κ - t * (lo / hi) * ℓ) :=
    mul_nonneg (by positivity) (by linarith)
  have f2 : 0 ≤ ε * (t * ℓ - θ * κ) := mul_nonneg hε0.le (by linarith)
  have swap_first_second_components : 0 ≤ ε ^ 2 * (θ * κ) := mul_nonneg (sq_nonneg _) (mul_nonneg h_siegel_exists h_nonneg_expression)
  nlinarith [f1, f2, swap_first_second_components]

end additive_combinatorics_sieve.difference_operator_inequalities
