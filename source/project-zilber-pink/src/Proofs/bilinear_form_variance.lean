module
public import Proofs.height_approximation_data
public import Proofs.cone_operation_properties
public import Proofs.coefficient_nnreal_shift
public import Proofs.spectrum_truncation_bounds
public import Proofs.integral_pairing_bounds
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

def squared_difference_integral_sum (N : Finset (OnePoint (ZMod p))) (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range n, ∫ μ in support_interval p,
    (1 / 2 : ℝ) * (((cone_scaled_sum N (fun _ i ν => t.toNNReal * (w_sequence t lam e om n i ν - sequence_x t lam e om n i ν)) m μ : ℝ)) ^ 2 -
      ((cone_defect_term N (fun _ i ν => t.toNNReal * (w_sequence t lam e om n i ν - sequence_x t lam e om n i ν)) m μ : ℝ)) ^ 2) ∂inverse_measure_on_Ico p

theorem elliptic_curve_modulus_property {n : ℕ} (E₁ E₂ : saturation_set → ZMod (p ^ n)) (w : OnePoint (ZMod p)) :
    cone_relation E₁ E₂ w (one_point_linear_combo E₁ E₂ w) (one_point_swap_combo E₁ E₂ w) := by
  induction w using OnePoint.rec with
  | infty =>
    refine ⟨!![0, 1; 1, 0], ?_, ?_, ?_, 1, fun ω => by simp⟩
    · simp [Matrix.det_fin_two]
    · funext ω
      simp [one_point_linear_combo, linear_combination_of_evaluations, Fin.sum_univ_two]
    · funext ω
      simp [one_point_swap_combo, linear_combination_of_evaluations, Fin.sum_univ_two]
  | coe s =>
    refine ⟨!![1, (s.val : ZMod (p ^ n)); 0, 1], ?_, ?_, ?_, 1, fun ω => by simp⟩
    · simp [Matrix.det_fin_two]
    · funext ω
      simp [one_point_linear_combo, linear_combination_of_evaluations, Fin.sum_univ_two]
    · funext ω
      simp [one_point_swap_combo, linear_combination_of_evaluations, Fin.sum_univ_two]

theorem scalar_mult_preserves_condition_additive_combinatorics_sieve {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (c : ℝ≥0) : decreasing_truncated_sequence_prop n (c • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul c, ⟨c * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd m μ) (by positivity)
  · rw [Pi.smul_apply, hz m hm', _root_.smul_zero]

theorem bilinear_form_symmetry_additive_combinatorics_sieve (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : inner_product_of_Z_up p n a b = inner_product_of_Z_up p n b a := by
  unfold inner_product_of_Z_up
  exact Finset.sum_congr rfl fun i _ => integral_pairing_properties.integral_product_invariance fun μ _ => mul_comm _ _

theorem bilinear_form_additivity_additive_combinatorics_sieve {n : ℕ} {a b c : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hb : decreasing_truncated_sequence_prop n b) (hc : decreasing_truncated_sequence_prop n c) :
    inner_product_of_Z_up p n (fun i μ => a i μ + b i μ) c = inner_product_of_Z_up p n a c + inner_product_of_Z_up p n b c := by
  unfold inner_product_of_Z_up
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨data_structure_bundle, h_sq_eq⟩ := ha.2.1
  obtain ⟨q_expansion_image_ball, h_extra_bound_2⟩ := hb.2.1
  obtain ⟨transfer_data_structure_weight_decomposition_proximity, hBc⟩ := hc.2.1
  exact integral_pairing_properties.integral_pairing_additive_in_first (ha.1 i) ⟨data_structure_bundle, fun μ => h_sq_eq i μ⟩ (hb.1 i) ⟨q_expansion_image_ball, fun μ => h_extra_bound_2 i μ⟩ (hc.1 i)
    ⟨transfer_data_structure_weight_decomposition_proximity, fun μ => hBc i μ⟩

theorem parallelogram_law_entropy {f g : ℝ → ℝ≥0} (hf : Measurable f) (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) (hg : Measurable g)
    (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) (hgf : ∀ μ ∈ support_interval p, g μ ≤ f μ) :
    inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p f) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p f) + inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p g) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p g) =
      inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (f + g)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (f + g)) / 2 + inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (f - g)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (f - g)) / 2 := by
  obtain ⟨class_preserves_equivalence, hBf⟩ := hfb
  obtain ⟨dc_condition, hBg⟩ := hgb
  have embed_to_r_vector :=
    additive_combinatorics_sieve.Cone.bounded_lift_in_cone (p := p) (hf.add hg) ⟨class_preserves_equivalence + dc_condition, fun μ => add_le_add (hBf μ) (hBg μ)⟩
  have pd := additive_combinatorics_sieve.Cone.bounded_lift_in_cone (p := p) (hf.sub hg) ⟨class_preserves_equivalence, fun μ => tsub_le_self.trans (hBf μ)⟩
  have pf := additive_combinatorics_sieve.Cone.bounded_lift_in_cone (p := p) hf ⟨class_preserves_equivalence, hBf⟩
  have growth_subalgebra := additive_combinatorics_sieve.Cone.bounded_lift_in_cone (p := p) hg ⟨dc_condition, hBg⟩
  unfold inner_product_module_map_teichmuller
  rw [← integral_add (additive_combinatorics_sieve.Cone.rep_mul_integrable pf.1 pf.1) (additive_combinatorics_sieve.Cone.rep_mul_integrable growth_subalgebra.1 growth_subalgebra.1), ← integral_div, ← integral_div,
    ← integral_add ((additive_combinatorics_sieve.Cone.rep_mul_integrable embed_to_r_vector.1 embed_to_r_vector.1).div_const 2) ((additive_combinatorics_sieve.Cone.rep_mul_integrable pd.1 pd.1).div_const 2)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [additive_combinatorics_sieve.predicate_monotone_in_radius_v2]
  by_cases hμ : μ ∈ support_interval p
  · simp only [Set.indicator_of_mem hμ, Pi.add_apply, Pi.sub_apply, NNReal.coe_add, NNReal.coe_sub (hgf μ hμ)]
    ring
  · simp [Set.indicator_of_notMem hμ]

theorem main_variance_bound_additive_combinatorics_sieve_3 (hW : prime_interval_and_condition_prop) {t lam e nat_le_mul_class : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0} (h : hypothesis_bundle_sequence_construction_and_weighted_identities t lam e nat_le_mul_class k i₀ n om)
    {convolution_arg_2 convolution_arg : saturation_set → ZMod (p ^ n)} (h_box_reduction : proper_analytic_action_data (pair_height_add convolution_arg_2 convolution_arg)) {N' : Finset (OnePoint (ZMod p))} {ε₁ δ : ℝ}
    (T : height_pair_approximation_data automorphic_data_structure_automorphic_equivariance_bounds n convolution_arg_2 convolution_arg t lam e k om N' ε₁ δ) {N : Finset (OnePoint (ZMod p))} (hN : N.card = k)
    (hNN : Disjoint N N') (hinf : (OnePoint.infty : OnePoint (ZMod p)) ∉ N) {M : ℝ} (hM : 1 ≤ M)
    (pair_weight_bound : inner_product_of_Z_up p n (pS t lam e om n) (pS t lam e om n) + inner_product_of_Z_up p n (q_sequence t lam e om n) (q_sequence t lam e om n) ≤ M)
    (hε₀ : 0 ≤ ε₁) (hε₁ : ε₁ ≤ 1) (w : linear_recurrence_and_polynomial_bounds p W.M) (hw : w.martingale_integrable) :
    ∑ v ∈ N, (martingale_type_via_monotone_linear_growth.derivation_image (proportional_entries_from (K := positive_valuation_set p) p v)
        (t.toNNReal • cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n (w_sequence t lam e om n) (sequence_x t lam e om n) convolution_arg_2 convolution_arg v) w - t * fin_sum_inclusion T.β.η w) - w.digit_weighted_with_piecewise_gamma ≤
      p_adic_norm_formula w ^ 2 / 2 + (1 / 2) * (lam ^ 2 * (inner_product_of_Z_up p n (composition_measurable_bounded_integrals t lam e om) (composition_measurable_bounded_integrals t lam e om) +
        inner_product_of_Z_up p n (base_error_term e om) (base_error_term e om)) + squared_difference_integral_sum N t lam e om n + 10 * lam ^ 2 * M * ε₁) := by
  classical
  have ht := h.good_state_pos
  have h_lam_nonneg : 0 ≤ lam := by rw [h.log_sum_expansion]; positivity
  have h_log_bound_45 : ((lam.toNNReal : ℝ≥0) : ℝ) = lam := Real.coe_toNNReal _ h_lam_nonneg
  have h_nnreal_eq : lam.toNNReal = (k : ℝ≥0) * t.toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_mul, h_log_bound_45, Real.coe_toNNReal _ ht.le, h.log_sum_expansion]
    simp
  obtain ⟨hpS, q_in_set, x_eq_phi_zero, h_eval_nonzero_3⟩ := for_pS_and_helpers h
  have b_bound_2 : decreasing_truncated_sequence_prop n (composition_measurable_bounded_integrals t lam e om) := (for_composite_functions h).1
  have h_abs_le : decreasing_truncated_sequence_prop n (base_error_term e om) := (for_composite_functions h).2
  have hpos : ∀ μ ∈ support_interval p, 0 < μ := fun μ hμ => one_pos.trans (spectrum_member_strict_bounds hW hμ).1
  have hint : ∀ i, ∀ μ ∈ support_interval p, sequence_x t lam e om n i μ ≤ w_sequence t lam e om n i μ ∧
      w_sequence t lam e om n (i + 1) μ ≤ sequence_x t lam e om n i μ := fun i μ hμ => (interlacing_bounds h i (hpos μ hμ)).2.1
  have hinv : ∀ v, Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) (proportional_entries_from (K := positive_valuation_set p) p v) = v :=
    fun v => Function.leftInverse_invFun (proportional_entries_from (K := positive_valuation_set p) p).injective v
  set z : OnePoint (ZMod p) → W.M.F :=
    fun v => t.toNNReal • cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n (w_sequence t lam e om n) (sequence_x t lam e om n) convolution_arg_2 convolution_arg v with hz
  have H := cone_map_composition_cone_evaluation_decomposition N z
  have total_coeff_degree : ∑ v ∈ N, (martingale_type_via_monotone_linear_growth.derivation_image (proportional_entries_from (K := positive_valuation_set p) p v) (z v) w - t * fin_sum_inclusion T.β.η w) - w.digit_weighted_with_piecewise_gamma =
      martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration (N.map (proportional_entries_from (K := positive_valuation_set p) p)) (fun v => z (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v)) w -
        lam * fin_sum_inclusion w T.β.η := by
    rw [martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration, Finset.sum_map, Finset.sum_sub_distrib, Finset.sum_const, hN, nsmul_eq_mul, hermitian_trace_form_symmetric T.β.η w]
    simp only [hinv]
    linear_combination (fin_sum_inclusion w T.β.η) * h.log_sum_expansion
  rw [total_coeff_degree]
  have h1 := H.le w hw
  have h2 := inner_lipschitz_in_second_arg w (cone_element_from_finset N z) (lam.toNNReal • T.β.η)
  rw [normed_smul_metric_space.inner_smul_right_normed_cone_structure, h_log_bound_45] at h2
  have hd := dist_sq_expansion_normed_cone_structure (cone_element_from_finset N z) (lam.toNNReal • T.β.η)
  rw [norm_smul_nnreal, normed_smul_metric_space.inner_smul_right_normed_cone_structure, h_log_bound_45] at hd
  have hframe : ∀ u, cone_relation convolution_arg_2 convolution_arg u (one_point_linear_combo convolution_arg_2 convolution_arg u) (one_point_swap_combo convolution_arg_2 convolution_arg u) := elliptic_curve_modulus_property convolution_arg_2 convolution_arg
  have hzf : (fun v => z (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v)) = fun v => t.toNNReal •
      (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (w_sequence t lam e om n) (one_point_linear_combo convolution_arg_2 convolution_arg (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v)) ⊞₂
        mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (sequence_x t lam e om n) (one_point_swap_combo convolution_arg_2 convolution_arg (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v))) := by
    funext v
    simp only [hz]
    rw [cone_decomposition_additive automorphic_data_structure_automorphic_equivariance_bounds x_eq_phi_zero h_eval_nonzero_3 hint h_box_reduction (hframe _)]
  have hnew := T.disjoint_card_cond N hNN hN (one_point_linear_combo convolution_arg_2 convolution_arg) (one_point_swap_combo convolution_arg_2 convolution_arg)
    (fun v _ => hframe v)
  have mod_range_le_2 := H.le T.β.η T.β.property_2
  rw [hzf] at mod_range_le_2
  rw [hermitian_trace_form_symmetric T.β.η] at mod_range_le_2

  have ha : ∀ _v : OnePoint (ZMod p), decreasing_truncated_sequence_prop n (t.toNNReal • w_sequence t lam e om n) :=
    fun _ => scalar_mult_preserves_condition_additive_combinatorics_sieve x_eq_phi_zero _
  have hc : ∀ _v : OnePoint (ZMod p), decreasing_truncated_sequence_prop n (t.toNNReal • sequence_x t lam e om n) :=
    fun _ => scalar_mult_preserves_condition_additive_combinatorics_sieve h_eval_nonzero_3 _
  have hac : ∀ (_v : OnePoint (ZMod p)) i, ∀ μ ∈ support_interval p,
      (t.toNNReal • sequence_x t lam e om n) i μ ≤ (t.toNNReal • w_sequence t lam e om n) i μ ∧
        (t.toNNReal • w_sequence t lam e om n) (i + 1) μ ≤ (t.toNNReal • sequence_x t lam e om n) i μ := by
    intro _ i μ hμ
    simp only [Pi.smul_apply, smul_eq_mul]
    exact ⟨mul_le_mul_of_nonneg_left (hint i μ hμ).1 (by positivity),
      mul_le_mul_of_nonneg_left (hint i μ hμ).2 (by positivity)⟩
  have bound_monotone_exponent := cone_squared_norm_upper_bound automorphic_data_structure_automorphic_equivariance_bounds (N := N) (a := fun _ => t.toNNReal • w_sequence t lam e om n)
    (c := fun _ => t.toNNReal • sequence_x t lam e om n) ha hc (fun v i μ hμ => (hac v i μ hμ).1) h_box_reduction
    (Z := fun _ : saturation_set => ()) (modular_update_probability.loc_implies_indep_trivial h_box_reduction.1) (y := fun _ => 0) (fun _ _ => fun g _ => smul_zero_eq_zero_indexed_family_kernel_3 g)
    OnePoint.infty
  have almost_every : (fun v => cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n ((fun _ => t.toNNReal • w_sequence t lam e om n) v)
      ((fun _ => t.toNNReal • sequence_x t lam e om n) v) convolution_arg_2 convolution_arg v ⊞₂ (fun _ => (0 : W.M.F)) v) = z := by
    funext v
    simp only [op_zero_right, hz]
    exact additive_combinatorics_sieve.Cone.step_function_structure_matrix_step_filtration_foundations.cone_map_smul automorphic_data_structure_automorphic_equivariance_bounds x_eq_phi_zero h_eval_nonzero_3 _ h_box_reduction v
  rw [almost_every, ← cone_max_via_embedding N z, martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3, lipschitz_homomorphism_fiber_function.vanishing_of_constant_function, norm_zero_normed_cone_structure_3,
    ← cone_energy_identity hW ha hc hac] at bound_monotone_exponent

  have hdiff : ((fun _ => t.toNNReal • w_sequence t lam e om n) - fun _ => t.toNNReal • sequence_x t lam e om n) =
      fun (_ : OnePoint (ZMod p)) i ν => t.toNNReal * w_sequence t lam e om n i ν - t.toNNReal * sequence_x t lam e om n i ν := by
    funext v i ν
    rfl
  have h_sum_bound_4 : cone_integral_difference p n N (fun _ => t.toNNReal • w_sequence t lam e om n) (fun _ => t.toNNReal • sequence_x t lam e om n) =
      squared_difference_integral_sum N t lam e om n := by
    have hd' : ((fun _ => t.toNNReal • w_sequence t lam e om n) - fun _ => t.toNNReal • sequence_x t lam e om n) =
        fun (_ : OnePoint (ZMod p)) i ν => t.toNNReal * (w_sequence t lam e om n i ν - sequence_x t lam e om n i ν) := by
      rw [hdiff]
      funext v i ν
      rw [mul_tsub]
    unfold cone_integral_difference squared_difference_integral_sum
    rw [hd', Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← integral_const_mul]

  have hA := cone_upper_sum_in_cone (N := N) hW ha hc hac
  have hC := cone_lower_sum_in_cone (N := N) hW ha hc hac
  have hCA := cone_upper_lower_interleave (N := N) hW ha hc hac
  have hsum := cone_upper_lower_sum_identity (N := N) ha hc hac
  have hsub := cone_upper_minus_lower_eq_diff (N := N) ha hc hac
  have gram_det_result : inner_product_of_Z_up p n (cone_upper_bound N (fun _ => t.toNNReal • w_sequence t lam e om n) (fun _ => t.toNNReal • sequence_x t lam e om n)) (cone_upper_bound N (fun _ => t.toNNReal • w_sequence t lam e om n) (fun _ => t.toNNReal • sequence_x t lam e om n)) + inner_product_of_Z_up p n (cone_lower_bound_cone_evaluation_decomposition_2 N (fun _ => t.toNNReal • w_sequence t lam e om n) (fun _ => t.toNNReal • sequence_x t lam e om n)) (cone_lower_bound_cone_evaluation_decomposition_2 N (fun _ => t.toNNReal • w_sequence t lam e om n) (fun _ => t.toNNReal • sequence_x t lam e om n)) =
      lam ^ 2 * (inner_product_of_Z_up p n (fun i μ => pS t lam e om n i μ + composition_measurable_bounded_integrals t lam e om i μ)
          (fun i μ => pS t lam e om n i μ + composition_measurable_bounded_integrals t lam e om i μ) +
        inner_product_of_Z_up p n (fun i μ => q_sequence t lam e om n i μ + base_error_term e om i μ) (fun i μ => q_sequence t lam e om n i μ + base_error_term e om i μ)) := by
    rw [← norm_eq_determinant hW h]
    simp only [inner_product_of_Z_up]
    rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    obtain ⟨integral_element_in_integral_closure_valuation_integral_closure_convergence, hBA⟩ := hA.2.1
    obtain ⟨theta_functoriality, hBC⟩ := hC.2.1
    rw [parallelogram_law_entropy (hA.1 m) ⟨integral_element_in_integral_closure_valuation_integral_closure_convergence, fun μ => hBA m μ⟩ (hC.1 m) ⟨theta_functoriality, fun μ => hBC m μ⟩
      fun μ hμ => (hCA m μ hμ).1]
    congr 1
    · congr 1
      refine integral_pairing_properties.integral_product_invariance fun μ hμ => ?_
      have e1 : (cone_upper_bound N (fun _ => t.toNNReal • w_sequence t lam e om n) (fun _ => t.toNNReal • sequence_x t lam e om n) m + cone_lower_bound_cone_evaluation_decomposition_2 N (fun _ => t.toNNReal • w_sequence t lam e om n) (fun _ => t.toNNReal • sequence_x t lam e om n) m) μ = lam.toNNReal * (w_sequence t lam e om n m μ + sequence_x t lam e om n m μ) := by
        rw [Pi.add_apply, hsum m μ hμ]
        simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_const, hN, nsmul_eq_mul, h_nnreal_eq]
        ring
      rw [e1]
    · congr 1
      refine integral_pairing_properties.integral_product_invariance fun μ hμ => ?_
      have e2 : (cone_upper_bound N (fun _ => t.toNNReal • w_sequence t lam e om n) (fun _ => t.toNNReal • sequence_x t lam e om n) m - cone_lower_bound_cone_evaluation_decomposition_2 N (fun _ => t.toNNReal • w_sequence t lam e om n) (fun _ => t.toNNReal • sequence_x t lam e om n) m) μ = scaled_combination_measurable_bounded_integrals t lam e om n m μ := by
        rw [Pi.sub_apply, hsub m μ hμ, hdiff]
        exact finset_weighted_sum_identity hW h N hN m (Finset.mem_range.1 hm) hμ
      rw [e2]
  rw [gram_det_result, h_sum_bound_4] at bound_monotone_exponent

  have hQ := additive_combinatorics_sieve.Cone.step_function_structure_matrix_step_filtration_foundations.norm_squared_formula_cone_pair_construction_and_distance automorphic_data_structure_automorphic_equivariance_bounds hpS q_in_set h_box_reduction OnePoint.infty
  have beta_prime_bound : p_adic_norm_formula T.β.η ≤ ε₁ + p_adic_norm_formula (cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n (pS t lam e om n) (q_sequence t lam e om n) convolution_arg_2 convolution_arg OnePoint.infty) := by
    rw [← martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3 T.β.η (proportional_entries_from (K := positive_valuation_set p) p OnePoint.infty)]
    have h3 := dist_triangle (T.β.η.box_sum_over_finite_set (proportional_entries_from (K := positive_valuation_set p) p OnePoint.infty))
      (cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n (pS t lam e om n) (q_sequence t lam e om n) convolution_arg_2 convolution_arg OnePoint.infty) 0
    have h4 := T.β.h_support_dist OnePoint.infty
    show dist _ 0 ≤ ε₁ + dist _ 0
    linarith
  have hx0 := norm_nonneg_normed_cone_structure_3 (cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n (pS t lam e om n) (q_sequence t lam e om n) convolution_arg_2 convolution_arg OnePoint.infty)
  have hy0 := norm_nonneg_normed_cone_structure_3 T.β.η
  have h_extra_41 : p_adic_norm_formula (cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n (pS t lam e om n) (q_sequence t lam e om n) convolution_arg_2 convolution_arg OnePoint.infty) ≤ M := by
    nlinarith
  have hy2 : p_adic_norm_formula T.β.η ^ 2 ≤ (ε₁ + p_adic_norm_formula (cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n (pS t lam e om n) (q_sequence t lam e om n) convolution_arg_2 convolution_arg OnePoint.infty)) ^ 2 :=
    pow_le_pow_left₀ hy0 beta_prime_bound 2
  have h_weierstrass_eq : p_adic_norm_formula T.β.η ^ 2 ≤ inner_product_of_Z_up p n (pS t lam e om n) (pS t lam e om n) +
      inner_product_of_Z_up p n (q_sequence t lam e om n) (q_sequence t lam e om n) + 3 * M * ε₁ := by
    nlinarith [mul_le_mul_of_nonneg_left h_extra_41 hε₀, mul_le_mul_of_nonneg_left hε₁ hε₀]
  have hpb := additive_combinatorics_sieve.Cone.step_function_structure_matrix_step_filtration_foundations.cone_property_additive hpS b_bound_2
  have hqb := additive_combinatorics_sieve.Cone.step_function_structure_matrix_step_filtration_foundations.cone_property_additive q_in_set h_abs_le
  have g1 : inner_product_of_Z_up p n (fun i μ => pS t lam e om n i μ + composition_measurable_bounded_integrals t lam e om i μ) (fun i μ => pS t lam e om n i μ + composition_measurable_bounded_integrals t lam e om i μ) = inner_product_of_Z_up p n (pS t lam e om n) (fun i μ => pS t lam e om n i μ + composition_measurable_bounded_integrals t lam e om i μ) +
      inner_product_of_Z_up p n (composition_measurable_bounded_integrals t lam e om) (fun i μ => pS t lam e om n i μ + composition_measurable_bounded_integrals t lam e om i μ) :=
    bilinear_form_additivity_additive_combinatorics_sieve (p := p) hpS b_bound_2 hpb
  have g2 := bilinear_form_additivity_additive_combinatorics_sieve (p := p) hpS b_bound_2 hpS
  have eta2_over_eta3_cubed := bilinear_form_additivity_additive_combinatorics_sieve (p := p) hpS b_bound_2 b_bound_2
  have analytic_zeta_polynomial_dependence_result : inner_product_of_Z_up p n (fun i μ => q_sequence t lam e om n i μ + base_error_term e om i μ) (fun i μ => q_sequence t lam e om n i μ + base_error_term e om i μ) = inner_product_of_Z_up p n (q_sequence t lam e om n) (fun i μ => q_sequence t lam e om n i μ + base_error_term e om i μ) +
      inner_product_of_Z_up p n (base_error_term e om) (fun i μ => q_sequence t lam e om n i μ + base_error_term e om i μ) :=
    bilinear_form_additivity_additive_combinatorics_sieve (p := p) q_in_set h_abs_le hqb
  have integer_null_vector_existence_result := bilinear_form_additivity_additive_combinatorics_sieve (p := p) q_in_set h_abs_le q_in_set
  have existence_bound_lie_auxiliary := bilinear_form_additivity_additive_combinatorics_sieve (p := p) q_in_set h_abs_le h_abs_le
  have s1 := bilinear_form_symmetry_additive_combinatorics_sieve (p := p) n (pS t lam e om n) (fun i μ => pS t lam e om n i μ + composition_measurable_bounded_integrals t lam e om i μ)
  have s2 := bilinear_form_symmetry_additive_combinatorics_sieve (p := p) n (composition_measurable_bounded_integrals t lam e om) (fun i μ => pS t lam e om n i μ + composition_measurable_bounded_integrals t lam e om i μ)
  have cancellation_mod_three := bilinear_form_symmetry_additive_combinatorics_sieve (p := p) n (pS t lam e om n) (composition_measurable_bounded_integrals t lam e om)
  have existence_bound_nat_param := bilinear_form_symmetry_additive_combinatorics_sieve (p := p) n (q_sequence t lam e om n) (fun i μ => q_sequence t lam e om n i μ + base_error_term e om i μ)
  have iterated_ack_right_bound := bilinear_form_symmetry_additive_combinatorics_sieve (p := p) n (base_error_term e om) (fun i μ => q_sequence t lam e om n i μ + base_error_term e om i μ)
  have e6_weight_finset := bilinear_form_symmetry_additive_combinatorics_sieve (p := p) n (q_sequence t lam e om n) (base_error_term e om)
  have hip := hnew.trans mod_range_le_2
  have h_lam_eq : 0 ≤ lam ^ 2 := sq_nonneg lam
  have matrix_right_inverse := mul_le_mul_of_nonneg_left h_weierstrass_eq h_lam_eq
  have matrix_left_inverse := mul_le_mul_of_nonneg_left hip (by positivity : (0 : ℝ) ≤ 2 * lam)
  have unit_shift_lemma : lam ^ 2 * ε₁ ≤ lam ^ 2 * (M * ε₁) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hε₀ hM) h_lam_eq
  have pair_four_eq_neg_2 : 0 ≤ lam ^ 2 * M * ε₁ := mul_nonneg (mul_nonneg h_lam_eq (by linarith)) hε₀
  have key : inner_product_of_Z_up p n (fun i μ => pS t lam e om n i μ + composition_measurable_bounded_integrals t lam e om i μ) (fun i μ => pS t lam e om n i μ + composition_measurable_bounded_integrals t lam e om i μ) +
      inner_product_of_Z_up p n (fun i μ => q_sequence t lam e om n i μ + base_error_term e om i μ) (fun i μ => q_sequence t lam e om n i μ + base_error_term e om i μ) - 2 * (inner_product_of_Z_up p n (fun i μ => pS t lam e om n i μ + composition_measurable_bounded_integrals t lam e om i μ) (pS t lam e om n) + inner_product_of_Z_up p n (fun i μ => q_sequence t lam e om n i μ + base_error_term e om i μ) (q_sequence t lam e om n)) + (inner_product_of_Z_up p n (pS t lam e om n) (pS t lam e om n) + inner_product_of_Z_up p n (q_sequence t lam e om n) (q_sequence t lam e om n)) = (inner_product_of_Z_up p n (composition_measurable_bounded_integrals t lam e om) (composition_measurable_bounded_integrals t lam e om) + inner_product_of_Z_up p n (base_error_term e om) (base_error_term e om)) := by
    linarith
  have h_sq_le_mq_bound : dist (cone_element_from_finset N z) (lam.toNNReal • T.β.η) ^ 2 ≤ lam ^ 2 * (inner_product_of_Z_up p n (composition_measurable_bounded_integrals t lam e om) (composition_measurable_bounded_integrals t lam e om) +
      inner_product_of_Z_up p n (base_error_term e om) (base_error_term e om)) + squared_difference_integral_sum N t lam e om n + 10 * lam ^ 2 * M * ε₁ := by
    rw [hd]
    linear_combination bound_monotone_exponent + matrix_right_inverse + matrix_left_inverse + 2 * unit_shift_lemma + 5 * pair_four_eq_neg_2 + lam ^ 2 * key
  linear_combination h1 + h2 + (1 / 2 : ℝ) * sq_nonneg (p_adic_norm_formula w - dist (cone_element_from_finset N z) (lam.toNNReal • T.β.η)) +
    (1 / 2 : ℝ) * h_sq_le_mq_bound

end additive_combinatorics_sieve
