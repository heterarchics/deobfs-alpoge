module
public import Proofs.cone_partition_bounds
public import Proofs.cone_volume_lower_bounds
public import Proofs.cone_integral_bound_2
public import Proofs.cone_integral_inequality_3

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

theorem cone_main_energy_inequality (hW : prime_interval_and_condition_prop) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : decreasing_truncated_sequence_prop n A)
    (hC : decreasing_truncated_sequence_prop n C) (hAC : ∀ m, ∀ μ ∈ support_interval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : proper_analytic_action_data (pair_height_add E₁ E₂))
    (lift_to_q_module_via_pi vec_to_int ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, decreasing_truncated_sequence_prop n (lift_to_q_module_via_pi j)) (h_extra_7 : ∀ j, decreasing_truncated_sequence_prop n (vec_to_int j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ support_interval p, (ρ j m μ : ℝ) ≤ μ)
    (h_teichmuller_mem : ∀ j m, ∀ μ ∈ support_interval p, C m μ < A m μ → vec_to_int j m μ + ρ j m μ ≤ lift_to_q_module_via_pi j m μ)
    (formally_smooth_2 : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ support_interval p, ρ j m μ ≤ t ∧ t ≤ lift_to_q_module_via_pi j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ support_interval p, vec_to_int j m μ ≤ lift_to_q_module_via_pi j m μ ∧ lift_to_q_module_via_pi j (m + 1) μ ≤ vec_to_int j m μ) {δ : ℝ} (hδ : 0 < δ) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ' : ℝ, 0 < δ' → δ' ≤ δ₀ → ∀ (ι : Type) [Fintype ι] (U : ι → Set ℝ), good_partition_def p δ' (cone_indicator_function p n A C ρ) U →
      ∀ (N : Finset (OnePoint (ZMod p))), Disjoint N N' → ∀ (alg_hom_rename : OnePoint (ZMod p) → J)
        (L L' : OnePoint (ZMod p) → saturation_set → ZMod (p ^ n)), (∀ v ∈ N, cone_relation E₁ E₂ v (L v) (L' v)) →
        ∑ v ∈ N, (inner_product_of_Z_up p n (lift_to_q_module_via_pi (alg_hom_rename v) + vec_to_int (alg_hom_rename v)) C +
            ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (vec_to_int (alg_hom_rename v) m + ρ (alg_hom_rename v) m)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (A m - C m)) -
            4 * n * (N'.card : ℝ)⁻¹ *
              ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (ρ (alg_hom_rename v) m)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (A m - C m))) -
          ∑ m ∈ Finset.range n, ∫ μ in support_interval p, ((A m μ : ℝ) - C m μ) * μ ∂inverse_measure_on_Ico p - N.card * δ ≤
        martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration (N.map (proportional_entries_from (K := positive_valuation_set p) p))
          (fun v => mollifier_function_construction S n (lift_to_q_module_via_pi (alg_hom_rename (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v))) (L (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v)) ⊞₂
            mollifier_function_construction S n (vec_to_int (alg_hom_rename (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v))) (L' (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v))) (cone_construction_cone_partition_and_integral_bounds S n N' U A C E₁ E₂) := by
  obtain ⟨integral_element_in_integral_closure_valuation_integral_closure_convergence, hBA⟩ := hA.2.1
  choose transfer_data_structure_weight_decomposition_proximity hBc using fun j => (h_extra_7 j).2.1
  set h_linear_comb_2 : ℝ≥0 := ∑ j, transfer_data_structure_weight_decomposition_proximity j with h_weight_sum_4
  have h_bound_cj : ∀ j m μ, vec_to_int j m μ ≤ h_linear_comb_2 := fun j m μ =>
    (hBc j m μ).trans (Finset.single_le_sum (f := transfer_data_structure_weight_decomposition_proximity) (fun _ _ => zero_le) (Finset.mem_univ j))
  set Λ : ℝ := (inverse_measure_on_Ico p).real Set.univ with lambda_def
  have h_norm_nonzero : 0 ≤ Λ := measureReal_nonneg
  have from_membership : (1 : ℝ) ≤ N'.card := by exact_mod_cast (show 1 ≤ N'.card by omega)
  have hε0 : 0 ≤ (N'.card : ℝ)⁻¹ := by positivity
  have epsilon_minus_one_mem : (N'.card : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ from_membership
  set domain_regular_axiom : ℝ := (1 + 4 * n) * (p ^ 2 + integral_element_in_integral_closure_valuation_integral_closure_convergence * p) + (2 * n + 3) * integral_element_in_integral_closure_valuation_integral_closure_convergence * p ^ 2 with h_dimension_def
  set hensel_lift_structure : ℝ := n * (h_linear_comb_2 * p * Λ + domain_regular_axiom * Λ) with hensel_lift_def
  have h_bound_product : 0 ≤ hensel_lift_structure := by positivity
  refine ⟨δ / (hensel_lift_structure + 1), by positivity, fun δ' delta_nonneg h_delta_bound_9 ι _ U hU N hNN' alg_hom_rename L L' h_val_bound_11 => ?_⟩
  have h_sum_bound_4 : δ' * hensel_lift_structure ≤ δ := by
    calc δ' * hensel_lift_structure ≤ δ / (hensel_lift_structure + 1) * hensel_lift_structure := mul_le_mul_of_nonneg_right h_delta_bound_9 h_bound_product
      _ ≤ δ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
  obtain ⟨hpos, hUI, hγ⟩ := support_properties (A := A) (C := C) (n := n) hU
  have hφ := cone_measure_construction hC hU.1 hU.2.1 hpos hU.2.2.1 hAC
  have complex_structure_sq : ∀ μ ∈ support_interval p, 1 < μ ∧ μ < p := fun μ hμ => by
    rw [hW.1 p] at hμ
    exact hμ
  have h_support_measurable : MeasurableSet (support_interval p) := by
    rw [hW.1 p]
    exact measurableSet_Ioo
  have hinv : ∀ v, Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) (proportional_entries_from (K := positive_valuation_set p) p v) = v := fun v =>
    Function.leftInverse_invFun (proportional_entries_from (K := positive_valuation_set p) p).injective v
  unfold cone_construction_cone_partition_and_integral_bounds
  refine le_trans ?_ ((cone_main_existence_and_bound S hW hN' hE hU.1 hU.2.1 hUI (infimum_ratio_def n U A C) hγ hφ).2.2.2
    (N.map (proportional_entries_from (K := positive_valuation_set p) p)) _)
  set function_definable : ℝ := 1 - (2 * n + 2) * (N'.card : ℝ)⁻¹ - (2 * n + 3) * δ' with h_func_def
  set equiv_data_structure_approximation_exponent_transfer : OnePoint (ZMod p) → ℕ × ι → ℝ := fun v q =>
    inner_product_of_Z_up p n (lift_to_q_module_via_pi (alg_hom_rename v) + vec_to_int (alg_hom_rename v)) (truncate_at_j q.1 (indicator_nnreal_module_map_teichmuller (U q.2))) +
      inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (vec_to_int (alg_hom_rename v) q.1)) (indicator_nnreal_module_map_teichmuller (U q.2)) +
      ((⨅ μ : U q.2, ρ (alg_hom_rename v) q.1 μ : ℝ≥0) : ℝ) * integral_single p (indicator_nnreal_module_map_teichmuller (U q.2)) * function_definable with h_integral_def
  have h_finite_set_3 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (infimum_ratio_def n U A C q.1 q.2 : ℝ) * (∑ v ∈ N, equiv_data_structure_approximation_exponent_transfer v q - inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller (U q.2)) (indicator_nnreal_module_map_teichmuller (U q.2))) ≤
        (infimum_ratio_def n U A C q.1 q.2 : ℝ) * martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration (N.map (proportional_entries_from (K := positive_valuation_set p) p))
          (fun v => mollifier_function_construction S n (lift_to_q_module_via_pi (alg_hom_rename (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v)))
              (L (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v)) ⊞₂
            mollifier_function_construction S n (vec_to_int (alg_hom_rename (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v)))
              (L' (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v))) (cone_normalized_average S n N' (U q.2) q.1 E₁ E₂) := by
    rintro ⟨m, i⟩ hq
    have hm : m < n := Finset.mem_range.1 (Finset.mem_product.1 hq).1
    rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ infimum_ratio_def n U A C m i from zero_le) with h0 | h_diag_im_lower_bound
    · simp [← h0]
    refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
    unfold martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration
    rw [Finset.sum_map]
    have eigenvalue_equation_for_P_e := cone_variance_upper_bound S hW (hU.1 i) (hUI i) hm hN' hE (E₁ := E₁) (E₂ := E₂)
    have hκ : 0 ≤ inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller (U i)) (indicator_nnreal_module_map_teichmuller (U i)) :=
      integral_nonneg fun μ => mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
    have h_c_bound_2 : (cone_normalized_average S n N' (U i) m E₁ E₂).digit_weighted_with_piecewise_gamma ≤ inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller (U i)) (indicator_nnreal_module_map_teichmuller (U i)) := by
      refine eigenvalue_equation_for_P_e.trans ?_
      nlinarith
    have boolean_component_weight : ∀ v ∈ N, equiv_data_structure_approximation_exponent_transfer v (m, i) ≤ martingale_type_via_monotone_linear_growth.derivation_image (proportional_entries_from (K := positive_valuation_set p) p v)
        (mollifier_function_construction S n (lift_to_q_module_via_pi (alg_hom_rename (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) (proportional_entries_from (K := positive_valuation_set p) p v))))
            (L (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) (proportional_entries_from (K := positive_valuation_set p) p v))) ⊞₂
          mollifier_function_construction S n (vec_to_int (alg_hom_rename (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) (proportional_entries_from (K := positive_valuation_set p) p v))))
            (L' (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) (proportional_entries_from (K := positive_valuation_set p) p v))))
        (cone_normalized_average S n N' (U i) m E₁ E₂) := by
      intro v boolean_component_weight
      rw [hinv v]
      obtain ⟨lo, hlo, h_ideal_factor⟩ := hU.2.2.2.1 i
      refine cone_sup_lower_bound S hW hN' hE (hU.1 i) (hUI i) hlo delta_nonneg.le h_ideal_factor hm
        (Finset.disjoint_left.1 hNN' boolean_component_weight) (h_val_bound_11 v boolean_component_weight) (haJ _) (h_extra_7 _)
        (fun μ hμ => (hρ _ _).2 μ (hUI i hμ)) (fun μ hμ => ?_) ?_
      · refine h_teichmuller_mem _ m μ (hUI i hμ) ?_
        have h1 := lower_bound_A_minus_C (A := A) (C := C) (U := U) hm hμ (hpos i μ hμ)
        have h2 : 0 < infimum_ratio_def n U A C m i * μ.toNNReal :=
          mul_pos h_diag_im_lower_bound (Real.toNNReal_pos.2 (hpos i μ hμ))
        exact tsub_pos_iff_lt.1 (h2.trans_le h1)
      · rcases formally_smooth_2 (alg_hom_rename v) with ⟨t, ht⟩ | hint
        · exact Or.inl ⟨t, fun μ hμ => ht m μ hμ⟩
        · exact Or.inr hint
    have := Finset.sum_le_sum boolean_component_weight
    simp only [equiv_data_structure_approximation_exponent_transfer] at this ⊢
    linarith
  have hcst : ∑ v ∈ N, inner_product_of_Z_up p n (lift_to_q_module_via_pi (alg_hom_rename v) + vec_to_int (alg_hom_rename v)) (corrected_coefficient_def n U A C) ≤
      martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration (N.map (proportional_entries_from (K := positive_valuation_set p) p))
          (fun v => mollifier_function_construction S n (lift_to_q_module_via_pi (alg_hom_rename (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v)))
              (L (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v)) ⊞₂
            mollifier_function_construction S n (vec_to_int (alg_hom_rename (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v)))
              (L' (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v)))
        (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements (chain_threshold_structure.main_conclusion_under_induction (positive_valuation_set p) p) (cone_construction_cone_evaluation_decomposition_2 S n (corrected_coefficient_def n U A C) (corrected_coefficient_def n U A C) E₁ E₂
          ((0 : ZMod p) : OnePoint (ZMod p)))) := by
    rw [martingale_type_via_monotone_linear_growth.energy_of_embedded, Finset.sum_map]
    refine Finset.sum_le_sum fun v boolean_component_weight => ?_
    simp only [hinv v]
    have h := cone_sup_lower_bound_general S (haJ (alg_hom_rename v)) (h_extra_7 (alg_hom_rename v)) hφ hφ (fun m μ _ => ⟨le_rfl, hφ.2.2.1 m μ⟩) hE (h_val_bound_11 v boolean_component_weight)
      ((0 : ZMod p) : OnePoint (ZMod p))
    have h0 : ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (lift_to_q_module_via_pi (alg_hom_rename v) m ⊓ vec_to_int (alg_hom_rename v) m))
        (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (corrected_coefficient_def n U A C m - corrected_coefficient_def n U A C m)) = 0 :=
      Finset.sum_eq_zero fun m _ => by simp [inner_product_module_map_teichmuller, additive_combinatorics_sieve.predicate_monotone_in_radius_v2]
    linarith
  have h_surj_8 : ∀ v ∈ N,
      inner_product_of_Z_up p n (lift_to_q_module_via_pi (alg_hom_rename v) + vec_to_int (alg_hom_rename v)) C +
          ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (vec_to_int (alg_hom_rename v) m + ρ (alg_hom_rename v) m)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (A m - C m)) -
          4 * n * (N'.card : ℝ)⁻¹ *
            ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (ρ (alg_hom_rename v) m)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (A m - C m)) ≤
        inner_product_of_Z_up p n (lift_to_q_module_via_pi (alg_hom_rename v) + vec_to_int (alg_hom_rename v)) (corrected_coefficient_def n U A C) +
          ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (infimum_ratio_def n U A C q.1 q.2 : ℝ) * equiv_data_structure_approximation_exponent_transfer v q + δ :=
    fun v _ => main_inequality_bound_cone_partition_and_integral_bounds hW hA hC hAC hBA h_bound_cj hρ delta_nonneg.le hU (alg_hom_rename v) (haJ (alg_hom_rename v)) (h_extra_7 (alg_hom_rename v)) hε0 epsilon_minus_one_mem h_sum_bound_4
  have h_red := cone_sum_integral_inequality hW hA hC hAC hU
  have hsum := Finset.sum_le_sum h_finite_set_3
  simp only [mul_sub, Finset.sum_sub_distrib] at hsum
  have hswap : ∑ v ∈ N, ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (infimum_ratio_def n U A C q.1 q.2 : ℝ) * equiv_data_structure_approximation_exponent_transfer v q =
      ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (infimum_ratio_def n U A C q.1 q.2 : ℝ) * ∑ v ∈ N, equiv_data_structure_approximation_exponent_transfer v q := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => (Finset.mul_sum _ _ _).symm
  have almost_every := Finset.sum_le_sum h_surj_8
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hswap] at almost_every
  linarith

end additive_combinatorics_sieve.Cone.cone_partition_and_integral_bounds
