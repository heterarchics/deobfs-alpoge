module
public import Proofs.cone_partition_bounds
public import Proofs.measurable_bounded_algebra
public import Proofs.spectrum_truncation_bounds
public import Proofs.cone_pair_construction
public import Proofs.cone_measurable_integral
public import Proofs.quadratic_step_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.cone_partition_and_integral_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}
  {E₁ E₂ : saturation_set → ZMod (p ^ n)} {A C : ℕ → ℝ → ℝ≥0} {J : Type} [Fintype J] {ι : Type} [Fintype ι]

theorem approximation_error_bound_cone_partition_and_integral_bounds (hW : prime_interval_and_condition_prop) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : decreasing_truncated_sequence_prop n A)
    (hC : decreasing_truncated_sequence_prop n C) (hAC : ∀ m, ∀ μ ∈ support_interval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : proper_analytic_action_data (pair_height_add E₁ E₂))
    (lift_to_q_module_via_pi vec_to_int ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, decreasing_truncated_sequence_prop n (lift_to_q_module_via_pi j)) (h_extra_7 : ∀ j, decreasing_truncated_sequence_prop n (vec_to_int j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ support_interval p, (ρ j m μ : ℝ) ≤ μ)
    (h_teichmuller_mem : ∀ j m, ∀ μ ∈ support_interval p, C m μ < A m μ → vec_to_int j m μ + ρ j m μ ≤ lift_to_q_module_via_pi j m μ)
    (formally_smooth_2 : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ support_interval p, ρ j m μ ≤ t ∧ t ≤ lift_to_q_module_via_pi j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ support_interval p, vec_to_int j m μ ≤ lift_to_q_module_via_pi j m μ ∧ lift_to_q_module_via_pi j (m + 1) μ ≤ vec_to_int j m μ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ' : ℝ, 0 < δ' → δ' ≤ δ₀ → ∀ (ι : Type) [Fintype ι] (U : ι → Set ℝ), good_partition_def p δ' (cone_indicator_function p n A C ρ) U →
      ∀ s : OnePoint (ZMod p), dist ((cone_construction_cone_partition_and_integral_bounds S n N' U A C E₁ E₂).box_sum_over_finite_set (proportional_entries_from (K := positive_valuation_set p) p s)) (cone_construction_cone_evaluation_decomposition_2 S n A C E₁ E₂ s) ≤
        (N'.card : ℝ)⁻¹ * √(2 * inner_product_of_Z_up p n (A - C) (A - C)) + δ := by
  obtain ⟨integral_element_in_integral_closure_valuation_integral_closure_convergence, hBA⟩ := hA.2.1
  have l_pos : 0 ≤ (inverse_measure_on_Ico p).real Set.univ := measureReal_nonneg
  have hK0 : 0 ≤ 2 * (p : ℝ) * integral_element_in_integral_closure_valuation_integral_closure_convergence + (p : ℝ) ^ 2 := by positivity
  have hD : 0 < (n : ℝ) * (2 * (p : ℝ) * integral_element_in_integral_closure_valuation_integral_closure_convergence + (p : ℝ) ^ 2) * (inverse_measure_on_Ico p).real Set.univ + 1 := by positivity
  refine ⟨min 1 (δ ^ 2 / ((n : ℝ) * (2 * (p : ℝ) * integral_element_in_integral_closure_valuation_integral_closure_convergence + (p : ℝ) ^ 2) * (inverse_measure_on_Ico p).real Set.univ + 1)),
    lt_min one_pos (by positivity), ?_⟩
  intro δ' h_delta_prime_bound h_delta_bound_9 ι _ U hU s
  have h_delta_le_half : δ' ≤ 1 := h_delta_bound_9.trans (min_le_left _ _)
  have delta_le_r_div_8 := (le_div_iff₀ hD).1 (h_delta_bound_9.trans (min_le_right _ _))
  obtain ⟨hpos, hUI, hγ⟩ := support_properties (A := A) (C := C) (n := n) hU
  obtain ⟨h_chi_mul_2, pairwise_disjoint_x, hUc, -, h_span_eq_2⟩ := hU
  have hφ := cone_measure_construction hC h_chi_mul_2 pairwise_disjoint_x hpos hUc hAC
  have last_component_5 := (cone_main_existence_and_bound S hW hN' hE h_chi_mul_2 pairwise_disjoint_x hUI (infimum_ratio_def n U A C) hγ hφ).2.2.1 s
  have hu1 : (N'.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N'.card))
  have hsC := optimal_partition_equals_C (n := n) pairwise_disjoint_x hpos hUc hAC
  have e1 : (fun m μ => cone_cumulative_sum_def n U (infimum_ratio_def n U A C) (corrected_coefficient_def n U A C) m μ + cone_weighted_sum_def U (infimum_ratio_def n U A C) m μ -
      (N'.card : ℝ≥0)⁻¹ * cone_weighted_sum_def U (infimum_ratio_def n U A C) m μ) =
      fun m μ => C m μ + (1 - (N'.card : ℝ≥0)⁻¹) * cone_weighted_sum_def U (infimum_ratio_def n U A C) m μ := by
    funext m μ
    rw [hsC, tsub_mul, one_mul, add_tsub_assoc_of_le (mul_le_of_le_one_left zero_le hu1)]
  have e2 : (fun m μ => cone_cumulative_sum_def n U (infimum_ratio_def n U A C) (corrected_coefficient_def n U A C) m μ +
      (N'.card : ℝ≥0)⁻¹ * cone_weighted_sum_def U (infimum_ratio_def n U A C) m μ) =
      fun m μ => C m μ + (N'.card : ℝ≥0)⁻¹ * cone_weighted_sum_def U (infimum_ratio_def n U A C) m μ := by
    funext m μ
    rw [hsC]
  unfold cone_construction_cone_partition_and_integral_bounds
  rw [last_component_5, e1, e2]
  have htm : ∀ m, Measurable (cone_weighted_sum_def U (infimum_ratio_def n U A C) m) := partition_function_measurable h_chi_mul_2 _
  have h_div_le_self_3 : ∀ m μ, cone_weighted_sum_def U (infimum_ratio_def n U A C) m μ ≤ A m μ - C m μ := partition_function_upper_bound_cone_partition_and_integral_bounds pairwise_disjoint_x hpos
  have t_zero_outside_support : ∀ m μ, μ ∉ support_interval p → cone_weighted_sum_def U (infimum_ratio_def n U A C) m μ = 0 :=
    fun m μ hμ => partition_function_vanishes_outside _ m fun i hi => hμ (hUI i hi)
  have alternative_bound_from_bundle_holds : ∀ m, n ≤ m → cone_weighted_sum_def U (infimum_ratio_def n U A C) m = 0 := fun m hm => by
    funext μ
    simp [cone_weighted_sum_def, hγ m hm]
  have hA' := quadratic_bounds_and_sequence_property_preservation.interpolation_preserves_property_quadratic_bounds_and_sequence_property_preservation hA hC hAC htm h_div_le_self_3 t_zero_outside_support alternative_bound_from_bundle_holds (s := 1 - (N'.card : ℝ≥0)⁻¹) tsub_le_self
  have hC' := quadratic_bounds_and_sequence_property_preservation.interpolation_preserves_property_quadratic_bounds_and_sequence_property_preservation hA hC hAC htm h_div_le_self_3 t_zero_outside_support alternative_bound_from_bundle_holds hu1
  have hd := distance_formula_cone_pair_construction_and_distance S hA' hC' hA hC hE s
  have main_result_diagonalization_polynomial_relations : ∀ {a : ℕ → ℝ → ℝ≥0}, decreasing_truncated_sequence_prop n a → ∀ i, measurable_bounded_integrals.measurable_bounded_measurable_bounded_integrals (fun μ => (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a i) μ : ℝ)) :=
    fun ha i => measurable_bounded_integrals.bounded_function_is_measurable_bounded (ha.1 i) (fun μ _ => ha.2.1.choose_spec i μ)
  have h_finite_3 : ∀ i, measurable_bounded_integrals.measurable_bounded_measurable_bounded_integrals (fun μ => (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p ((A - C) i) μ : ℝ)) :=
    fun i => measurable_bounded_integrals.bounded_function_is_measurable_bounded ((hA.1 i).sub (hC.1 i)) (fun μ _ => tsub_le_self.trans (hBA i μ))
  have existence_special_eigenvector : ∀ i < n, l2_distance_squared p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p ((fun m μ => C m μ + (1 - (N'.card : ℝ≥0)⁻¹) * cone_weighted_sum_def U (infimum_ratio_def n U A C) m μ) i))
        (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (A i)) +
      l2_distance_squared p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p ((fun m μ => C m μ + (N'.card : ℝ≥0)⁻¹ * cone_weighted_sum_def U (infimum_ratio_def n U A C) m μ) i))
        (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (C i)) ≤
      2 * ((N'.card : ℝ≥0)⁻¹ : ℝ) ^ 2 * inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p ((A - C) i)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p ((A - C) i)) +
        δ' * (2 * (p : ℝ) * integral_element_in_integral_closure_valuation_integral_closure_convergence + (p : ℝ) ^ 2) * (inverse_measure_on_Ico p).real Set.univ := by
    intro i hi
    have bound_iterated := quadratic_bounds_and_sequence_property_preservation.square_preserves_property ((main_result_diagonalization_polynomial_relations hA' i).sub_2 (main_result_diagonalization_polynomial_relations hA i))
    have k_leq_R_bound := quadratic_bounds_and_sequence_property_preservation.square_preserves_property ((main_result_diagonalization_polynomial_relations hC' i).sub_2 (main_result_diagonalization_polynomial_relations hC i))
    have card_le_two_pow_T := ((h_finite_3 i).mul (h_finite_3 i)).small_scalar_mul (2 * ((N'.card : ℝ≥0)⁻¹ : ℝ) ^ 2)
    have block_matrix_assembly : measurable_bounded_integrals.measurable_bounded_measurable_bounded_integrals (fun _ : ℝ => δ' * (2 * (p : ℝ) * integral_element_in_integral_closure_valuation_integral_closure_convergence + (p : ℝ) ^ 2)) :=
      ⟨measurable_const, _, fun _ => le_abs_self _⟩
    simp only [l2_distance_squared, inner_product_module_map_teichmuller]
    rw [measurable_bounded_integrals.nonneg_valuation_additive bound_iterated k_leq_R_bound]
    calc _ ≤ ∫ μ, (2 * ((N'.card : ℝ≥0)⁻¹ : ℝ) ^ 2 *
            ((additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p ((A - C) i) μ : ℝ) * (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p ((A - C) i) μ : ℝ)) +
            δ' * (2 * (p : ℝ) * integral_element_in_integral_closure_valuation_integral_closure_convergence + (p : ℝ) ^ 2)) ∂inverse_measure_on_Ico p := by
          refine integral_mono (bound_iterated.add k_leq_R_bound).smooth_function_integrable (card_le_two_pow_T.add block_matrix_assembly).smooth_function_integrable fun μ => ?_
          dsimp only
          by_cases hμ : μ ∈ support_interval p
          · simp only [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_mem hμ]
            obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hUc.symm ▸ hμ : μ ∈ ⋃ i, U i)
            have hμ0 := hpos j μ hj
            have hμp := (spectrum_member_strict_bounds hW hμ).2
            have hCA := (hAC i μ hμ).1
            have hw : ((A i μ : ℝ) - C i μ) / μ - δ' ≤ (infimum_ratio_def n U A C i j : ℝ) := by
              rcases le_or_gt (((A i μ : ℝ) - C i μ) / μ - δ') 0 with h | h
              · exact h.trans (NNReal.coe_nonneg _)
              · refine Real.toNNReal_le_iff_le_coe.1 ?_
                unfold infimum_ratio_def
                simp only [hi, ↓reduceIte]
                have : Nonempty (U j) := ⟨⟨μ, hj⟩⟩
                refine le_ciInf fun x => ?_
                have hx := x.2
                have h_ui_apply := hUI j hx
                have hx0 := hpos j x hx
                have ho := h_span_eq_2 (Sum.inl ⟨i, hi⟩) j μ hj x hx
                simp only [cone_indicator_function, Sum.elim_inl, Set.indicator_of_mem hμ, Set.indicator_of_mem h_ui_apply] at ho
                rw [Real.toNNReal_le_iff_le_coe, NNReal.coe_div, NNReal.coe_sub (hAC i x h_ui_apply).1,
                  Real.coe_toNNReal _ hx0.le]
                have := (abs_le.1 ho).2
                linarith
            have h_diff_bound : ((A i μ : ℝ) - C i μ) - (infimum_ratio_def n U A C i j : ℝ) * μ ≤ δ' * μ := by
              have := mul_le_mul_of_nonneg_right hw hμ0.le
              rw [sub_mul, div_mul_cancel₀ _ hμ0.ne'] at this
              linarith
            have ht : (cone_weighted_sum_def U (infimum_ratio_def n U A C) i μ : ℝ) = (infimum_ratio_def n U A C i j : ℝ) * μ := by
              rw [partition_function_on_member pairwise_disjoint_x _ _ hj, NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le]
            have h_cone_weighted_bound : (cone_weighted_sum_def U (infimum_ratio_def n U A C) i μ : ℝ) ≤ (A i μ : ℝ) - C i μ := by
              have := NNReal.coe_le_coe.2 (h_div_le_self_3 i μ)
              rwa [NNReal.coe_sub hCA] at this
            have hq := quadratic_bounds_and_sequence_property_preservation.quadratic_bound_with_parameters_quadratic_bounds_and_sequence_property_preservation (u := ((N'.card : ℝ))⁻¹) (τ := (A i μ : ℝ) - C i μ)
              (t := (cone_weighted_sum_def U (infimum_ratio_def n U A C) i μ : ℝ)) (μ := μ) (B := integral_element_in_integral_closure_valuation_integral_closure_convergence) (P := p) (by positivity)
              (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N'.card))) (NNReal.coe_nonneg _) h_cone_weighted_bound (by rw [ht]; exact h_diff_bound) h_delta_prime_bound.le h_delta_le_half hμp.le
              hμ0.le (by have := hBA i μ; have := NNReal.coe_nonneg (C i μ); push_cast at *; linarith)
            have c2 : ((A - C) i μ : ℝ) = (A i μ : ℝ) - C i μ := NNReal.coe_sub hCA
            rw [c2, NNReal.coe_add, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_sub hu1, NNReal.coe_one,
              NNReal.coe_inv, NNReal.coe_natCast]
            calc _ = ((cone_weighted_sum_def U (infimum_ratio_def n U A C) i μ : ℝ) - ((N'.card : ℝ))⁻¹ * cone_weighted_sum_def U (infimum_ratio_def n U A C) i μ -
                  ((A i μ : ℝ) - C i μ)) ^ 2 + (((N'.card : ℝ))⁻¹ * cone_weighted_sum_def U (infimum_ratio_def n U A C) i μ) ^ 2 := by ring
              _ ≤ _ := hq
              _ = _ := by ring
          · simp only [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_notMem hμ, NNReal.coe_zero, sub_zero, mul_zero, zero_add]
            norm_num
            positivity
      _ = _ := by
          rw [integral_add card_le_two_pow_T.smooth_function_integrable block_matrix_assembly.smooth_function_integrable, integral_const_mul, integral_const, smul_eq_mul]
          ring
  have hG : 0 ≤ inner_product_of_Z_up p n (A - C) (A - C) :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun μ => by positivity
  have hsq : dist (cone_construction_cone_evaluation_decomposition_2 S n (fun m μ => C m μ + (1 - (N'.card : ℝ≥0)⁻¹) * cone_weighted_sum_def U (infimum_ratio_def n U A C) m μ)
      (fun m μ => C m μ + (N'.card : ℝ≥0)⁻¹ * cone_weighted_sum_def U (infimum_ratio_def n U A C) m μ) E₁ E₂ s)
      (cone_construction_cone_evaluation_decomposition_2 S n A C E₁ E₂ s) ^ 2 ≤ 2 * ((N'.card : ℝ))⁻¹ ^ 2 * inner_product_of_Z_up p n (A - C) (A - C) + δ ^ 2 := by
    rw [hd]
    unfold defect_log inner_product_of_Z_up
    rw [← Finset.sum_add_distrib]
    calc _ ≤ ∑ i ∈ Finset.range n, (2 * ((N'.card : ℝ≥0)⁻¹ : ℝ) ^ 2 *
          inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p ((A - C) i)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p ((A - C) i)) +
          δ' * (2 * (p : ℝ) * integral_element_in_integral_closure_valuation_integral_closure_convergence + (p : ℝ) ^ 2) * (inverse_measure_on_Ico p).real Set.univ) :=
          Finset.sum_le_sum fun i hi => existence_special_eigenvector i (Finset.mem_range.1 hi)
      _ = 2 * ((N'.card : ℝ))⁻¹ ^ 2 * ∑ i ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p ((A - C) i)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p ((A - C) i)) +
          n * (δ' * (2 * (p : ℝ) * integral_element_in_integral_closure_valuation_integral_closure_convergence + (p : ℝ) ^ 2) * (inverse_measure_on_Ico p).real Set.univ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ _ := by
          have h0 : 0 ≤ (n : ℝ) * (2 * (p : ℝ) * integral_element_in_integral_closure_valuation_integral_closure_convergence + (p : ℝ) ^ 2) * (inverse_measure_on_Ico p).real Set.univ := by positivity
          nlinarith
  have hs := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 2 * inner_product_of_Z_up p n (A - C) (A - C))
  have transition_matrix_existence : 0 ≤ ((N'.card : ℝ))⁻¹ := by positivity
  have h_log_height_nonneg_3 : 0 ≤ ((N'.card : ℝ))⁻¹ * √(2 * inner_product_of_Z_up p n (A - C) (A - C)) + δ := by positivity
  refine (pow_le_pow_iff_left₀ dist_nonneg h_log_height_nonneg_3 two_ne_zero).1 (hsq.trans ?_)
  have e : (((N'.card : ℝ))⁻¹ * √(2 * inner_product_of_Z_up p n (A - C) (A - C)) + δ) ^ 2 =
      ((N'.card : ℝ))⁻¹ ^ 2 * √(2 * inner_product_of_Z_up p n (A - C) (A - C)) ^ 2 +
        2 * (((N'.card : ℝ))⁻¹ * √(2 * inner_product_of_Z_up p n (A - C) (A - C))) * δ + δ ^ 2 := by ring
  rw [e, hs]
  nlinarith [mul_nonneg (mul_nonneg transition_matrix_existence (Real.sqrt_nonneg (2 * inner_product_of_Z_up p n (A - C) (A - C)))) hδ.le]

theorem lower_bound_on_functional (hW : prime_interval_and_condition_prop) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : decreasing_truncated_sequence_prop n A)
    (hC : decreasing_truncated_sequence_prop n C) (hAC : ∀ m, ∀ μ ∈ support_interval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : proper_analytic_action_data (pair_height_add E₁ E₂))
    (lift_to_q_module_via_pi vec_to_int ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, decreasing_truncated_sequence_prop n (lift_to_q_module_via_pi j)) (h_extra_7 : ∀ j, decreasing_truncated_sequence_prop n (vec_to_int j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ support_interval p, (ρ j m μ : ℝ) ≤ μ)
    (h_teichmuller_mem : ∀ j m, ∀ μ ∈ support_interval p, C m μ < A m μ → vec_to_int j m μ + ρ j m μ ≤ lift_to_q_module_via_pi j m μ)
    (formally_smooth_2 : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ support_interval p, ρ j m μ ≤ t ∧ t ≤ lift_to_q_module_via_pi j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ support_interval p, vec_to_int j m μ ≤ lift_to_q_module_via_pi j m μ ∧ lift_to_q_module_via_pi j (m + 1) μ ≤ vec_to_int j m μ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ' : ℝ, 0 < δ' → δ' ≤ δ₀ → ∀ (ι : Type) [Fintype ι] (U : ι → Set ℝ), good_partition_def p δ' (cone_indicator_function p n A C ρ) U →
      ∀ B : partition_block, -lift_sum_formula p n A - lift_sum_formula p n C - δ ≤ fin_sum_inclusion (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ (B.neg_2 W)) (cone_construction_cone_partition_and_integral_bounds S n N' U A C E₁ E₂) := by
  refine ⟨1, one_pos, fun δ' h_delta_prime_bound _ ι _ U hU B => ?_⟩
  obtain ⟨hpos, hUI, hγ⟩ := support_properties (A := A) (C := C) (n := n) hU
  have hφ := cone_measure_construction hC hU.1 hU.2.1 hpos hU.2.2.1 hAC
  have almost_every : ∀ (a c : ℕ → ℝ → ℝ≥0), decreasing_truncated_sequence_prop n a → decreasing_truncated_sequence_prop n c → ∀ w : OnePoint (ZMod p),
      -(lift_sum_formula p n a + lift_sum_formula p n c) ≤ fin_sum_inclusion (cone_construction_cone_evaluation_decomposition_2 S n a c E₁ E₂ w) (B.neg_2 W) := by
    intro a c ha hc w
    rw [additive_combinatorics_sieve.Cone.step_function_structure_matrix_step_filtration_foundations.cone_eval_rewrite]
    have := cone_lower_bound_cone_evaluation_decomposition_3 S (additive_combinatorics_sieve.Cone.step_function_structure_matrix_step_filtration_foundations.pairwise_cone_property ha hc) (additive_combinatorics_sieve.Cone.step_function_structure_matrix_step_filtration_foundations.pair_cone_preserves_property hE w) B
    simpa [Fin.sum_univ_two] using this
  have h_finite_set_3 : ∀ V : Set ℝ, MeasurableSet V → ∀ b : ℝ≥0, (∀ μ, indicator_nnreal_module_map_teichmuller V μ ≤ b) → ∀ m, m < n →
      -(lift_sum_formula p n (truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller V)) + lift_sum_formula p n (truncate_at_j m (indicator_nnreal_module_map_teichmuller V))) ≤
        fin_sum_inclusion (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ (B.neg_2 W)) (cone_normalized_average S n N' V m E₁ E₂) := by
    intro V hV b hb m hm
    have hgm : Measurable (indicator_nnreal_module_map_teichmuller V) := Measurable.indicator measurable_real_toNNReal hV
    have ha : decreasing_truncated_sequence_prop n (truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller V)) := quadratic_bounds_and_sequence_property_preservation.bounded_measurable_gives_cone_condition (by omega) hgm hb
    have hc : decreasing_truncated_sequence_prop n (truncate_at_j m (indicator_nnreal_module_map_teichmuller V)) := quadratic_bounds_and_sequence_property_preservation.bounded_measurable_gives_cone_condition (by omega) hgm hb
    have hk : (0 : ℝ) < N'.card := by exact_mod_cast (by omega : 0 < N'.card)
    unfold cone_normalized_average
    rw [inner_smul_right_normed_cone_structure]
    have hg := cone_sum_bound_via_projection N' (fun v => cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller V)) (truncate_at_j m (indicator_nnreal_module_map_teichmuller V)) E₁ E₂ v) (B.neg_2 W)
    have hs := Finset.sum_le_sum fun w (_ : w ∈ N') => almost_every _ _ ha hc w
    rw [Finset.sum_const, nsmul_eq_mul] at hs
    have hinv : (((N'.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (N'.card : ℝ)⁻¹ := by push_cast; rfl
    rw [hinv, le_inv_mul_iff₀ hk]
    linarith
  unfold cone_construction_cone_partition_and_integral_bounds cone_measure_def
  set γ := infimum_ratio_def n U A C with h_gcd_def
  set φ := corrected_coefficient_def n U A C with phi_def
  choose lo h_lo_nonneg_2 eighth_arg using hU.2.2.2.1
  have hgb : ∀ i, ∀ μ, indicator_nnreal_module_map_teichmuller (U i) μ ≤ ((1 + δ') * lo i).toNNReal := by
    intro i μ
    by_cases hμ : μ ∈ U i
    · simp only [indicator_nnreal_module_map_teichmuller, Set.indicator_of_mem hμ]
      exact Real.toNNReal_le_toNNReal (eighth_arg i hμ).2
    · simp [indicator_nnreal_module_map_teichmuller, Set.indicator_of_notMem hμ]
  have top_val_eq : ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (γ q.1 q.2 : ℝ) *
      (lift_sum_formula p n (truncate_at_j (q.1 + 1) (indicator_nnreal_module_map_teichmuller (U q.2))) + lift_sum_formula p n (truncate_at_j q.1 (indicator_nnreal_module_map_teichmuller (U q.2)))) +
      (lift_sum_formula p n φ + lift_sum_formula p n φ) ≤ lift_sum_formula p n A + lift_sum_formula p n C := by
    have step_indicator_fixed : ∀ i, additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (indicator_nnreal_module_map_teichmuller (U i)) = indicator_nnreal_module_map_teichmuller (U i) := by
      intro i
      funext μ
      by_cases hμ : μ ∈ U i
      · simp [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_mem (hUI i hμ)]
      · by_cases h2 : μ ∈ support_interval p <;> simp [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, h2, indicator_nnreal_module_map_teichmuller, Set.indicator_of_notMem hμ]
    have fiber_count_indexed : ∀ k, k ≤ n → ∀ x : ℝ, ∑ j ∈ Finset.range n, (if j < k then x else 0) = k * x := by
      intro k hk x
      rw [← Finset.sum_filter, show (Finset.range n).filter (· < k) = Finset.range k by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        omega]
      simp
    have measurable_bdd_above : ∀ i, measurable_bdd_above_on_Ico p (indicator_nnreal_module_map_teichmuller (U i)) := fun i =>
      ⟨Measurable.indicator measurable_real_toNNReal (hU.1 i), ⟨_, by rintro _ ⟨x, -, rfl⟩; exact hgb i x⟩⟩
    obtain ⟨integral_element_in_integral_closure_valuation_integral_closure_convergence, hBA⟩ := hA.2.1
    have h_loc_component : ∀ m μ, cone_weighted_sum_def U γ m μ ≤ A m μ := fun m μ =>
      (partition_function_upper_bound_cone_partition_and_integral_bounds (n := n) hU.2.1 hpos m μ).trans tsub_le_self
    have h_measurable_bdd_above : ∀ m, measurable_bdd_above_on_Ico p (cone_weighted_sum_def U γ m) := fun m =>
      ⟨partition_function_measurable hU.1 γ m, ⟨integral_element_in_integral_closure_valuation_integral_closure_convergence, by rintro _ ⟨x, -, rfl⟩; exact (h_loc_component m x).trans (hBA m x)⟩⟩
    have solve_linear_system : ∀ i k, k ≤ n → lift_sum_formula p n (truncate_at_j k (indicator_nnreal_module_map_teichmuller (U i))) = k * integral_single p (indicator_nnreal_module_map_teichmuller (U i)) := by
      intro i k hk
      unfold lift_sum_formula
      rw [← fiber_count_indexed k hk]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold truncate_at_j
      split_ifs
      · rw [step_indicator_fixed i]
      · simp [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, integral_single]
    have uniform_scaling_bound : ∀ m, integral_single p (cone_weighted_sum_def U γ m) = ∑ i, (γ m i : ℝ) * integral_single p (indicator_nnreal_module_map_teichmuller (U i)) := by
      intro m
      unfold integral_single cone_weighted_sum_def
      push_cast
      rw [integral_finsetSum _ fun i _ => (cone_function_integrable (measurable_bdd_above i)).const_mul _]
      exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
    have zmod_two : ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (γ q.1 q.2 : ℝ) *
        (lift_sum_formula p n (truncate_at_j (q.1 + 1) (indicator_nnreal_module_map_teichmuller (U q.2))) + lift_sum_formula p n (truncate_at_j q.1 (indicator_nnreal_module_map_teichmuller (U q.2)))) =
        ∑ m ∈ Finset.range n, (2 * (m : ℝ) + 1) * integral_single p (cone_weighted_sum_def U γ m) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' := Finset.mem_range.1 hm
      rw [uniform_scaling_bound, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [solve_linear_system i (m + 1) (by omega), solve_linear_system i m (by omega)]
      push_cast
      ring
    have surjectivity_from_section : ∀ j, integral_single p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (C j)) = integral_single p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (φ j)) +
        ∑ m ∈ (Finset.range n).filter (j < ·), integral_single p (cone_weighted_sum_def U γ m) := by
      intro j
      have existence_special_eigenvector : ∀ μ, (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (C j) μ : ℝ) =
          additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (φ j) μ + ∑ m ∈ (Finset.range n).filter (j < ·), (cone_weighted_sum_def U γ m μ : ℝ) := by
        intro μ
        by_cases hμ : μ ∈ support_interval p
        · simp only [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_mem hμ]
          rw [← optimal_partition_equals_C (n := n) hU.2.1 hpos hU.2.2.1 hAC j μ]
          simp only [cone_cumulative_sum_def, NNReal.coe_add, NNReal.coe_sum]
          rfl
        · have hμ' : ∀ i, μ ∉ U i := fun i h => hμ (hUI i h)
          simp [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_notMem hμ, partition_function_vanishes_outside _ _ hμ']
      unfold integral_single
      simp_rw [existence_special_eigenvector]
      rw [integral_add (cone_function_integrable (quadratic_bounds_and_sequence_property_preservation.sieve_construction_is_valid hφ j))
          (integrable_finsetSum _ fun m _ => cone_function_integrable (h_measurable_bdd_above m)),
        integral_finsetSum _ fun m _ => cone_function_integrable (h_measurable_bdd_above m)]
    have compactness_and_coefficient_bounds : ∀ j, integral_single p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (C j)) + integral_single p (cone_weighted_sum_def U γ j) ≤ integral_single p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (A j)) := by
      intro j
      unfold integral_single
      rw [← integral_add (cone_function_integrable (quadratic_bounds_and_sequence_property_preservation.sieve_construction_is_valid hC j)) (cone_function_integrable (h_measurable_bdd_above j))]
      refine integral_mono ((cone_function_integrable (quadratic_bounds_and_sequence_property_preservation.sieve_construction_is_valid hC j)).add (cone_function_integrable (h_measurable_bdd_above j)))
        (cone_function_integrable (quadratic_bounds_and_sequence_property_preservation.sieve_construction_is_valid hA j)) fun μ => ?_
      by_cases hμ : μ ∈ support_interval p
      · simp only [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_mem hμ]
        have h1 := partition_function_upper_bound_cone_partition_and_integral_bounds (n := n) (A := A) (C := C) hU.2.1 hpos j μ
        have h2 := (hAC j μ hμ).1
        have h3 : C j μ + cone_weighted_sum_def U γ j μ ≤ A j μ :=
          calc C j μ + cone_weighted_sum_def U γ j μ ≤ C j μ + (A j μ - C j μ) := add_le_add_right h1 _
            _ = A j μ := add_tsub_cancel_of_le h2
        exact_mod_cast h3
      · have hμ' : ∀ i, μ ∉ U i := fun i h => hμ (hUI i h)
        simp [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_notMem hμ, partition_function_vanishes_outside _ _ hμ']
    have prime_ideal_from_open_set : ∑ j ∈ Finset.range n, ∑ m ∈ (Finset.range n).filter (j < ·), integral_single p (cone_weighted_sum_def U γ m) =
        ∑ m ∈ Finset.range n, (m : ℝ) * integral_single p (cone_weighted_sum_def U γ m) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m hm => fiber_count_indexed m (Finset.mem_range.1 hm).le _
    have h_max_ideal_prop : lift_sum_formula p n φ = lift_sum_formula p n C - ∑ m ∈ Finset.range n, (m : ℝ) * integral_single p (cone_weighted_sum_def U γ m) := by
      unfold lift_sum_formula
      rw [← prime_ideal_from_open_set, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [surjectivity_from_section j]; ring
    have h_key_result_3 : lift_sum_formula p n C + ∑ m ∈ Finset.range n, integral_single p (cone_weighted_sum_def U γ m) ≤ lift_sum_formula p n A := by
      unfold lift_sum_formula
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => compactness_and_coefficient_bounds j
    have hsplit : ∑ m ∈ Finset.range n, (2 * (m : ℝ) + 1) * integral_single p (cone_weighted_sum_def U γ m) =
        2 * ∑ m ∈ Finset.range n, (m : ℝ) * integral_single p (cone_weighted_sum_def U γ m) +
          ∑ m ∈ Finset.range n, integral_single p (cone_weighted_sum_def U γ m) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [zmod_two, hsplit, h_max_ideal_prop]
    linarith
  have h1 := additive_pairing (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ (B.neg_2 W))
    (span_of_finset_pairwise (Finset.range n ×ˢ Finset.univ) fun q : ℕ × ι => γ q.1 q.2 • cone_normalized_average S n N' (U q.2) q.1 E₁ E₂)
    (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ (cone_construction_cone_evaluation_decomposition_2 S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p))))
  have h2 := pairing_finset_sum (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ (B.neg_2 W)) (Finset.range n ×ˢ Finset.univ)
    fun q : ℕ × ι => γ q.1 q.2 • cone_normalized_average S n N' (U q.2) q.1 E₁ E₂
  simp only [inner_smul_right_normed_cone_structure] at h2
  rw [martingale_type_via_monotone_linear_growth.frame_distance_equality] at h1
  have h3 := almost_every φ φ hφ hφ ((0 : ZMod p) : OnePoint (ZMod p))
  rw [hermitian_trace_form_symmetric] at h3
  have h4 : ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (γ q.1 q.2 : ℝ) *
      -(lift_sum_formula p n (truncate_at_j (q.1 + 1) (indicator_nnreal_module_map_teichmuller (U q.2))) + lift_sum_formula p n (truncate_at_j q.1 (indicator_nnreal_module_map_teichmuller (U q.2)))) ≤
      ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (γ q.1 q.2 : ℝ) *
        fin_sum_inclusion (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ (B.neg_2 W)) (cone_normalized_average S n N' (U q.2) q.1 E₁ E₂) :=
    Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left
      (h_finite_set_3 (U q.2) (hU.1 q.2) _ (hgb q.2) q.1 (Finset.mem_range.1 (Finset.mem_product.1 hq).1)) (NNReal.coe_nonneg _)
  simp only [mul_neg, Finset.sum_neg_distrib] at h4
  linarith

end additive_combinatorics_sieve.Cone.cone_partition_and_integral_bounds
