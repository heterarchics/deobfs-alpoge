module
public import Proofs.cone_partition_function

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

def cone_indicator_function (p n : ℕ) (A C : ℕ → ℝ → ℝ≥0) {J : Type} (ρ : J → ℕ → ℝ → ℝ≥0) : Fin n ⊕ (J × Fin n) → ℝ → ℝ :=
  Sum.elim (fun m => (support_interval p).indicator fun μ => ((A m μ : ℝ) - C m μ) / μ)
    (fun q => (support_interval p).indicator fun μ => (ρ q.1 q.2 μ : ℝ))

def cone_construction_cone_partition_and_integral_bounds (S : zeta_measure_structure D) (n : ℕ) (N' : Finset (OnePoint (ZMod p))) (U : ι → Set ℝ) (A C : ℕ → ℝ → ℝ≥0)
    (E₁ E₂ : saturation_set → ZMod (p ^ n)) : linear_recurrence_and_polynomial_bounds p W.M :=
  cone_measure_def S n N' U (infimum_ratio_def n U A C) (corrected_coefficient_def n U A C) E₁ E₂

omit [Fintype ι] [Fintype J] in
theorem measurable_set_condition_cone_partition_and_integral_bounds (hW : prime_interval_and_condition_prop) {V : Set ℝ} (hV : MeasurableSet V) (h_field_cond : V ⊆ support_interval p) {j : ℕ}
    (hj : j ≤ n) : decreasing_truncated_sequence_prop n (truncate_at_j j (indicator_nnreal_module_map_teichmuller V)) := by
  refine ⟨fun m => ?_, ⟨(p : ℝ).toNNReal, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [truncate_at_j]
    split_ifs
    · exact Measurable.indicator measurable_real_toNNReal hV
    · exact measurable_const
  · simp only [truncate_at_j]
    split_ifs
    · by_cases hμ : μ ∈ V
      · have h := h_field_cond hμ
        rw [hW.1 p] at h
        simp only [indicator_nnreal_module_map_teichmuller, Set.indicator_of_mem hμ]
        exact Real.toNNReal_le_toNNReal h.2.le
      · simp [indicator_nnreal_module_map_teichmuller, Set.indicator_of_notMem hμ]
    · exact zero_le
  · simp only [truncate_at_j]
    split_ifs <;> first | exact le_rfl | exact zero_le | (exfalso; omega)
  · simp only [truncate_at_j]
    rw [if_neg (by omega)]

theorem support_properties {δ' : ℝ} {κ : Type} {f : κ → ℝ → ℝ} {U : ι → Set ℝ} (hU : good_partition_def p δ' f U) :
    (∀ i, ∀ μ ∈ U i, 0 < μ) ∧ (∀ i, U i ⊆ support_interval p) ∧ ∀ m, n ≤ m → infimum_ratio_def n U A C m = 0 := by
  obtain ⟨-, -, hUc, hlo, -⟩ := hU
  refine ⟨fun i μ hμ => ?_, fun i => (Set.subset_iUnion U i).trans hUc.le, fun m hm => ?_⟩
  · obtain ⟨lo, h_lo_nonneg_2, hsub⟩ := hlo i
    exact lt_of_lt_of_le h_lo_nonneg_2 (hsub hμ).1
  · funext i
    simp [infimum_ratio_def, not_lt.2 hm]

omit [Fintype J] in
theorem cone_function_measurable_bounded (hW : prime_interval_and_condition_prop) (hA : decreasing_truncated_sequence_prop n A) (hC : decreasing_truncated_sequence_prop n C) (ρ : J → ℕ → ℝ → ℝ≥0)
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ support_interval p, (ρ j m μ : ℝ) ≤ μ) :
    ∀ k, Measurable (cone_indicator_function p n A C ρ k) ∧ ∃ B : ℝ, ∀ μ, |cone_indicator_function p n A C ρ k μ| ≤ B := by
  have complex_structure_sq : MeasurableSet (support_interval p) := by
    rw [hW.1 p]
    exact measurableSet_Ioo
  obtain ⟨integral_element_in_integral_closure_valuation_integral_closure_convergence, hBA⟩ := hA.2.1
  obtain ⟨theta_functoriality, hBC⟩ := hC.2.1
  intro k
  rcases k with m | q
  · simp only [cone_indicator_function, Sum.elim_inl]
    refine ⟨Measurable.indicator ((((hA.1 m).coe_nnreal_real).sub (hC.1 m).coe_nnreal_real).div measurable_id) complex_structure_sq,
      integral_element_in_integral_closure_valuation_integral_closure_convergence + theta_functoriality, fun μ => ?_⟩
    by_cases hμ : μ ∈ support_interval p
    · rw [Set.indicator_of_mem hμ]
      have h1 : (1 : ℝ) < μ := by
        have h := hμ
        rw [hW.1 p] at h
        exact h.1
      rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < μ)]
      refine (div_le_self (abs_nonneg _) h1.le).trans ?_
      have hA' : ((A m μ : ℝ)) ≤ integral_element_in_integral_closure_valuation_integral_closure_convergence := by exact_mod_cast hBA m μ
      have hC' : ((C m μ : ℝ)) ≤ theta_functoriality := by exact_mod_cast hBC m μ
      have h0 : (0 : ℝ) ≤ A m μ := NNReal.coe_nonneg _
      have k_nonneg : (0 : ℝ) ≤ C m μ := NNReal.coe_nonneg _
      rw [abs_le]
      constructor <;> push_cast <;> linarith
    · rw [Set.indicator_of_notMem hμ, abs_zero]
      positivity
  · simp only [cone_indicator_function, Sum.elim_inr]
    refine ⟨Measurable.indicator (hρ q.1 q.2).1.coe_nnreal_real complex_structure_sq, p, fun μ => ?_⟩
    by_cases hμ : μ ∈ support_interval p
    · rw [Set.indicator_of_mem hμ, abs_of_nonneg (NNReal.coe_nonneg _)]
      have h := hμ
      rw [hW.1 p] at h
      exact ((hρ q.1 q.2).2 μ hμ).trans h.2.le
    · rw [Set.indicator_of_notMem hμ, abs_zero]
      positivity

theorem cone_main_property (hW : prime_interval_and_condition_prop) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : decreasing_truncated_sequence_prop n A)
    (hC : decreasing_truncated_sequence_prop n C) (hAC : ∀ m, ∀ μ ∈ support_interval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : proper_analytic_action_data (pair_height_add E₁ E₂))
    (lift_to_q_module_via_pi vec_to_int ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, decreasing_truncated_sequence_prop n (lift_to_q_module_via_pi j)) (h_extra_7 : ∀ j, decreasing_truncated_sequence_prop n (vec_to_int j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ support_interval p, (ρ j m μ : ℝ) ≤ μ)
    (h_teichmuller_mem : ∀ j m, ∀ μ ∈ support_interval p, C m μ < A m μ → vec_to_int j m μ + ρ j m μ ≤ lift_to_q_module_via_pi j m μ)
    (formally_smooth_2 : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ support_interval p, ρ j m μ ≤ t ∧ t ≤ lift_to_q_module_via_pi j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ support_interval p, vec_to_int j m μ ≤ lift_to_q_module_via_pi j m μ ∧ lift_to_q_module_via_pi j (m + 1) μ ≤ vec_to_int j m μ) {δ' : ℝ} {U : ι → Set ℝ} (hU : good_partition_def p δ' (cone_indicator_function p n A C ρ) U) : (cone_construction_cone_partition_and_integral_bounds S n N' U A C E₁ E₂).martingale_integrable := by
  obtain ⟨hpos, hUI, hγ⟩ := support_properties (A := A) (C := C) (n := n) hU
  exact (cone_main_existence_and_bound S hW hN' hE hU.1 hU.2.1 hUI (infimum_ratio_def n U A C) hγ
    (cone_measure_construction hC hU.1 hU.2.1 hpos hU.2.2.1 hAC)).1

theorem cone_pointwise_bound_cone_partition_and_integral_bounds (hW : prime_interval_and_condition_prop) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : decreasing_truncated_sequence_prop n A)
    (hC : decreasing_truncated_sequence_prop n C) (hAC : ∀ m, ∀ μ ∈ support_interval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : proper_analytic_action_data (pair_height_add E₁ E₂))
    (lift_to_q_module_via_pi vec_to_int ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, decreasing_truncated_sequence_prop n (lift_to_q_module_via_pi j)) (h_extra_7 : ∀ j, decreasing_truncated_sequence_prop n (vec_to_int j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ support_interval p, (ρ j m μ : ℝ) ≤ μ)
    (h_teichmuller_mem : ∀ j m, ∀ μ ∈ support_interval p, C m μ < A m μ → vec_to_int j m μ + ρ j m μ ≤ lift_to_q_module_via_pi j m μ)
    (formally_smooth_2 : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ support_interval p, ρ j m μ ≤ t ∧ t ≤ lift_to_q_module_via_pi j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ support_interval p, vec_to_int j m μ ≤ lift_to_q_module_via_pi j m μ ∧ lift_to_q_module_via_pi j (m + 1) μ ≤ vec_to_int j m μ) {δ' : ℝ} {U : ι → Set ℝ} (hU : good_partition_def p δ' (cone_indicator_function p n A C ρ) U) :
    ∀ s : OnePoint (positive_valuation_set p), stabilizer_of_coloring (pair_height_add E₁ E₂) ((cone_construction_cone_partition_and_integral_bounds S n N' U A C E₁ E₂).box_sum_over_finite_set s) := by
  obtain ⟨hpos, hUI, hγ⟩ := support_properties (A := A) (C := C) (n := n) hU
  exact (cone_main_existence_and_bound S hW hN' hE hU.1 hU.2.1 hUI (infimum_ratio_def n U A C) hγ
    (cone_measure_construction hC hU.1 hU.2.1 hpos hU.2.2.1 hAC)).2.1

theorem cone_nonnegativity (hW : prime_interval_and_condition_prop) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : decreasing_truncated_sequence_prop n A)
    (hC : decreasing_truncated_sequence_prop n C) (hAC : ∀ m, ∀ μ ∈ support_interval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : proper_analytic_action_data (pair_height_add E₁ E₂))
    (lift_to_q_module_via_pi vec_to_int ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, decreasing_truncated_sequence_prop n (lift_to_q_module_via_pi j)) (h_extra_7 : ∀ j, decreasing_truncated_sequence_prop n (vec_to_int j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ support_interval p, (ρ j m μ : ℝ) ≤ μ)
    (h_teichmuller_mem : ∀ j m, ∀ μ ∈ support_interval p, C m μ < A m μ → vec_to_int j m μ + ρ j m μ ≤ lift_to_q_module_via_pi j m μ)
    (formally_smooth_2 : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ support_interval p, ρ j m μ ≤ t ∧ t ≤ lift_to_q_module_via_pi j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ support_interval p, vec_to_int j m μ ≤ lift_to_q_module_via_pi j m μ ∧ lift_to_q_module_via_pi j (m + 1) μ ≤ vec_to_int j m μ) {δ' : ℝ} {U : ι → Set ℝ} (hU : good_partition_def p δ' (cone_indicator_function p n A C ρ) U) :
    ∀ u : W.M.F, exists_coloring_stabilizer_probabilistic_independence_bounds_3 u → 0 ≤ fin_sum_inclusion (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ u) (cone_construction_cone_partition_and_integral_bounds S n N' U A C E₁ E₂) := by
  obtain ⟨hpos, hUI, hγ⟩ := support_properties (A := A) (C := C) (n := n) hU
  have hφ := cone_measure_construction hC hU.1 hU.2.1 hpos hU.2.2.1 hAC
  intro u hu
  have almost_every : ∀ {b e : ℕ → ℝ → ℝ≥0}, decreasing_truncated_sequence_prop n b → decreasing_truncated_sequence_prop n e → ∀ w,
      0 ≤ fin_sum_inclusion u (cone_construction_cone_evaluation_decomposition_2 S n b e E₁ E₂ w) := by
    intro b e hb he w
    have hl := (single_update_comb_eq (p := p) hE w).1
    simp only [cone_construction_cone_evaluation_decomposition_2, scaled_ker_projection]
    have h1 := cone_inner_product_nonneg S hb (proper_analytic_action_data.prod_fst_x hl) hu
    have h2 := cone_inner_product_nonneg S he (proper_analytic_action_data.snd hl) hu
    rw [hermitian_trace_form_symmetric] at h1 h2
    linarith [additive_pairing u (mollifier_function_construction S n b (one_point_linear_combo E₁ E₂ w)) (mollifier_function_construction S n e (one_point_swap_combo E₁ E₂ w))]
  unfold cone_construction_cone_partition_and_integral_bounds cone_measure_def
  refine le_trans ?_ (additive_pairing _ _ _)
  refine add_nonneg ?_ ?_
  · refine le_trans ?_ (pairing_finset_sum _ _ _)
    refine Finset.sum_nonneg fun q hq => ?_
    rw [inner_smul_right_normed_cone_structure]
    refine mul_nonneg (NNReal.coe_nonneg _) ?_
    have hm : q.1 < n := Finset.mem_range.1 (Finset.mem_product.1 hq).1
    have hg := cone_sum_bound_by_norm S hW (hU.1 q.2) (hUI q.2) hm hN' hE u
    refine le_trans (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun w _ => almost_every ?_ ?_ w)) hg
    · exact measurable_set_condition_cone_partition_and_integral_bounds hW (hU.1 q.2) (hUI q.2) (by omega)
    · exact measurable_set_condition_cone_partition_and_integral_bounds hW (hU.1 q.2) (hUI q.2) (by omega)
  · rw [martingale_type_via_monotone_linear_growth.frame_distance_equality]
    exact almost_every hφ hφ _

theorem valuation_subadditivity_cone_partition_and_integral_bounds {K : Type} [Field K] [Infinite K] {Λ : chain_threshold_structure K} {M : finite_strict_complete_distance.{0} K} {κ : Type} (t : Finset κ)
    (ξ : κ → martingale_type_via_monotone_linear_growth Λ M) : (span_of_finset_pairwise t ξ).cyclic_vector_property_cartan_subalgebra_spectral ≤ ∑ i ∈ t, (ξ i).cyclic_vector_property_cartan_subalgebra_spectral := by
  have h0 : (0 : martingale_type_via_monotone_linear_growth Λ M).cyclic_vector_property_cartan_subalgebra_spectral = 0 := by
    rw [← normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3 (0 : martingale_type_via_monotone_linear_growth Λ M), martingale_type_via_monotone_linear_growth.norm_scalar_mul_martingale_evaluation_projection_properties]
    simp
  have key : ∀ l : List κ, ((l.map ξ).foldr (· ⊞₂ ·) 0 : martingale_type_via_monotone_linear_growth Λ M).cyclic_vector_property_cartan_subalgebra_spectral ≤ (l.map fun i => (ξ i).cyclic_vector_property_cartan_subalgebra_spectral).sum := by
    intro l
    induction l with
    | nil => simp [h0]
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons, List.sum_cons]
      exact (martingale_type_via_monotone_linear_growth.norm_subadditive_martingale_evaluation_projection_properties _ _).trans (add_le_add le_rfl ih)
  rw [← Finset.sum_map_toList]
  exact key t.toList

theorem cone_integral_bound_cone_partition_and_integral_bounds (hW : prime_interval_and_condition_prop) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : decreasing_truncated_sequence_prop n A)
    (hC : decreasing_truncated_sequence_prop n C) (hAC : ∀ m, ∀ μ ∈ support_interval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : proper_analytic_action_data (pair_height_add E₁ E₂))
    (lift_to_q_module_via_pi vec_to_int ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, decreasing_truncated_sequence_prop n (lift_to_q_module_via_pi j)) (h_extra_7 : ∀ j, decreasing_truncated_sequence_prop n (vec_to_int j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ support_interval p, (ρ j m μ : ℝ) ≤ μ)
    (h_teichmuller_mem : ∀ j m, ∀ μ ∈ support_interval p, C m μ < A m μ → vec_to_int j m μ + ρ j m μ ≤ lift_to_q_module_via_pi j m μ)
    (formally_smooth_2 : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ support_interval p, ρ j m μ ≤ t ∧ t ≤ lift_to_q_module_via_pi j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ support_interval p, vec_to_int j m μ ≤ lift_to_q_module_via_pi j m μ ∧ lift_to_q_module_via_pi j (m + 1) μ ≤ vec_to_int j m μ) {δ' : ℝ} {U : ι → Set ℝ} (hU : good_partition_def p δ' (cone_indicator_function p n A C ρ) U) :
    (cone_construction_cone_partition_and_integral_bounds S n N' U A C E₁ E₂).digit_weighted_with_piecewise_gamma ≤ ∑ m ∈ Finset.range n, ∫ μ in support_interval p, ((A m μ : ℝ) - C m μ) * μ ∂inverse_measure_on_Ico p := by
  classical
  haveI hfm : IsFiniteMeasure (inverse_measure_on_Ico p) := by
    haveI : IsFiniteMeasure (volume.restrict (Set.Ico (1 : ℝ) p)) :=
      isFiniteMeasure_restrict.2 measure_Ico_lt_top.ne
    have hinv : Integrable (fun μ : ℝ => μ⁻¹) (volume.restrict (Set.Ico (1 : ℝ) p)) := by
      refine Integrable.of_bound measurable_inv.aestronglyMeasurable 1
        ((ae_restrict_iff' measurableSet_Ico).2 (ae_of_all _ fun μ hμ => ?_))
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 (by linarith [hμ.1]))]
      exact inv_le_one_of_one_le₀ hμ.1
    unfold inverse_measure_on_Ico
    exact isFiniteMeasure_withDensity_ofReal hinv.2
  obtain ⟨hpos, hUI, -⟩ := support_properties (A := A) (C := C) (n := n) hU
  have complex_structure_sq : MeasurableSet (support_interval p) := by
    rw [hW.1 p]
    exact measurableSet_Ioo
  have hmem : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), q.1 < n :=
    fun q hq => Finset.mem_range.1 (Finset.mem_product.1 hq).1
  have hfin : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (cone_normalized_average S n N' (U q.2) q.1 E₁ E₂).martingale_integrable :=
    fun q hq => cone_measurable_set_property S hW (hU.1 q.2) (hUI q.2) (hmem q hq) hN' hE
  have h_valuation_bound_5 : (cone_construction_cone_partition_and_integral_bounds S n N' U A C E₁ E₂).cyclic_vector_property_cartan_subalgebra_spectral ≤ ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (infimum_ratio_def n U A C q.1 q.2 : ENNReal) * (cone_normalized_average S n N' (U q.2) q.1 E₁ E₂).cyclic_vector_property_cartan_subalgebra_spectral := by
    unfold cone_construction_cone_partition_and_integral_bounds cone_measure_def
    refine (martingale_type_via_monotone_linear_growth.norm_subadditive_martingale_evaluation_projection_properties _ _).trans ?_
    rw [martingale_type_via_monotone_linear_growth.principal_norm_zero, add_zero]
    exact (valuation_subadditivity_cone_partition_and_integral_bounds _ _).trans (le_of_eq (Finset.sum_congr rfl fun q _ => martingale_type_via_monotone_linear_growth.norm_scalar_mul_martingale_evaluation_projection_properties _ _))
  have kernel_nonzero : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (infimum_ratio_def n U A C q.1 q.2 : ENNReal) * (cone_normalized_average S n N' (U q.2) q.1 E₁ E₂).cyclic_vector_property_cartan_subalgebra_spectral ≠ ⊤ :=
    fun q hq => ENNReal.mul_ne_top ENNReal.coe_ne_top (hfin q hq)
  have h1 : (cone_construction_cone_partition_and_integral_bounds S n N' U A C E₁ E₂).digit_weighted_with_piecewise_gamma ≤ ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (infimum_ratio_def n U A C q.1 q.2 : ℝ) * (cone_normalized_average S n N' (U q.2) q.1 E₁ E₂).digit_weighted_with_piecewise_gamma := by
    have h := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 kernel_nonzero) h_valuation_bound_5
    rw [ENNReal.toReal_sum kernel_nonzero] at h
    simpa only [martingale_type_via_monotone_linear_growth.digit_weighted_with_piecewise_gamma, ENNReal.toReal_mul, ENNReal.coe_toReal] using h
  have h2 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (infimum_ratio_def n U A C q.1 q.2 : ℝ) * (cone_normalized_average S n N' (U q.2) q.1 E₁ E₂).digit_weighted_with_piecewise_gamma ≤
        (infimum_ratio_def n U A C q.1 q.2 : ℝ) * inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller (U q.2)) (indicator_nnreal_module_map_teichmuller (U q.2)) := by
    intro q hq
    refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
    have hd := cone_variance_upper_bound S hW (hU.1 q.2) (hUI q.2) (hmem q hq) hN' hE
    have h_inner_product_map : 0 ≤ inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller (U q.2)) (indicator_nnreal_module_map_teichmuller (U q.2)) := by
      unfold inner_product_module_map_teichmuller
      exact integral_nonneg fun μ => by positivity
    have hk : 0 ≤ (N'.card : ℝ)⁻¹ := by positivity
    nlinarith
  have h_length_bound_2 : ∀ i μ, (indicator_nnreal_module_map_teichmuller (U i) μ : ℝ) ≤ p := by
    intro i μ
    by_cases hμ : μ ∈ U i
    · have h := hUI i hμ
      rw [hW.1 p] at h
      simp only [indicator_nnreal_module_map_teichmuller, Set.indicator_of_mem hμ, Real.coe_toNNReal _ (hpos i μ hμ).le]
      exact h.2.le
    · simp [indicator_nnreal_module_map_teichmuller, Set.indicator_of_notMem hμ]
  have h3 : ∀ m, ∑ i, (infimum_ratio_def n U A C m i : ℝ) * inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller (U i)) (indicator_nnreal_module_map_teichmuller (U i)) ≤
      ∫ μ in support_interval p, ((A m μ : ℝ) - C m μ) * μ ∂inverse_measure_on_Ico p := by
    intro m
    have hmeas : ∀ i, Measurable fun μ => (indicator_nnreal_module_map_teichmuller (U i) μ : ℝ) * indicator_nnreal_module_map_teichmuller (U i) μ := fun i =>
      have h := (Measurable.indicator measurable_real_toNNReal (hU.1 i)).coe_nnreal_real
      h.mul h
    have hint : ∀ i ∈ (Finset.univ : Finset ι),
        Integrable (fun μ => (infimum_ratio_def n U A C m i : ℝ) * ((indicator_nnreal_module_map_teichmuller (U i) μ : ℝ) * indicator_nnreal_module_map_teichmuller (U i) μ)) (inverse_measure_on_Ico p) := by
      intro i _
      refine (Integrable.of_bound (hmeas i).aestronglyMeasurable ((p : ℝ) * p)
        (ae_of_all _ fun μ => ?_)).const_mul _
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul (h_length_bound_2 i μ) (h_length_bound_2 i μ) (NNReal.coe_nonneg _) (Nat.cast_nonneg _)
    have existence_special_eigenvector : ∀ μ, ∑ i, (infimum_ratio_def n U A C m i : ℝ) * ((indicator_nnreal_module_map_teichmuller (U i) μ : ℝ) * indicator_nnreal_module_map_teichmuller (U i) μ) =
        (cone_weighted_sum_def U (infimum_ratio_def n U A C) m μ : ℝ) * (μ.toNNReal : ℝ) := by
      intro μ
      unfold cone_weighted_sum_def
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hμ : μ ∈ U i
      · simp only [indicator_nnreal_module_map_teichmuller, Set.indicator_of_mem hμ]
        ring
      · simp [indicator_nnreal_module_map_teichmuller, Set.indicator_of_notMem hμ]
    have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ μ, μ ∉ support_interval p → (cone_weighted_sum_def U (infimum_ratio_def n U A C) m μ : ℝ) * (μ.toNNReal : ℝ) = 0 := by
      intro μ hμ
      rw [partition_function_vanishes_outside _ _ fun i hi => hμ (hUI i hi)]
      simp
    obtain ⟨integral_element_in_integral_closure_valuation_integral_closure_convergence, hBA⟩ := hA.2.1
    obtain ⟨theta_functoriality, hBC⟩ := hC.2.1
    have hf_int : Integrable (fun μ => (cone_weighted_sum_def U (infimum_ratio_def n U A C) m μ : ℝ) * (μ.toNNReal : ℝ)) (inverse_measure_on_Ico p) := by
      refine Integrable.of_bound (((partition_function_measurable hU.1 _ m).coe_nnreal_real).mul
        measurable_real_toNNReal.coe_nnreal_real).aestronglyMeasurable ((integral_element_in_integral_closure_valuation_integral_closure_convergence : ℝ) * p) (ae_of_all _ fun μ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      by_cases hμ : μ ∈ support_interval p
      · have h := hμ
        rw [hW.1 p] at h
        have hs := partition_function_upper_bound_cone_partition_and_integral_bounds (n := n) (A := A) (C := C) hU.2.1 hpos m μ
        have hs' : (cone_weighted_sum_def U (infimum_ratio_def n U A C) m μ : ℝ) ≤ integral_element_in_integral_closure_valuation_integral_closure_convergence := by
          have : cone_weighted_sum_def U (infimum_ratio_def n U A C) m μ ≤ integral_element_in_integral_closure_valuation_integral_closure_convergence := hs.trans (tsub_le_self.trans (hBA m μ))
          exact_mod_cast this
        rw [Real.coe_toNNReal _ (by linarith [h.1])]
        exact mul_le_mul hs' h.2.le (by linarith [h.1]) (NNReal.coe_nonneg _)
      · rw [house_zero_eq_zero_house_function_and_theta_polynomials μ hμ]
        positivity
    have hg_int : IntegrableOn (fun μ => ((A m μ : ℝ) - C m μ) * μ) (support_interval p) (inverse_measure_on_Ico p) := by
      show Integrable (fun μ => ((A m μ : ℝ) - C m μ) * μ) ((inverse_measure_on_Ico p).restrict (support_interval p))
      refine Integrable.of_bound ((((hA.1 m).coe_nnreal_real).sub (hC.1 m).coe_nnreal_real).mul
        measurable_id).aestronglyMeasurable (((integral_element_in_integral_closure_valuation_integral_closure_convergence : ℝ) + theta_functoriality) * p) ((ae_restrict_iff' complex_structure_sq).2 (ae_of_all _ fun μ hμ => ?_))
      have h := hμ
      rw [hW.1 p] at h
      have hA' : ((A m μ : ℝ)) ≤ integral_element_in_integral_closure_valuation_integral_closure_convergence := by exact_mod_cast hBA m μ
      have hC' : ((C m μ : ℝ)) ≤ theta_functoriality := by exact_mod_cast hBC m μ
      have h0 : (0 : ℝ) ≤ A m μ := NNReal.coe_nonneg _
      have k_nonneg : (0 : ℝ) ≤ C m μ := NNReal.coe_nonneg _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith [h.1] : (0 : ℝ) < μ)]
      have habs : |(A m μ : ℝ) - C m μ| ≤ integral_element_in_integral_closure_valuation_integral_closure_convergence + theta_functoriality := by
        rw [abs_le]
        constructor <;> linarith
      exact mul_le_mul habs h.2.le (by linarith [h.1]) (by positivity)
    calc ∑ i, (infimum_ratio_def n U A C m i : ℝ) * inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller (U i)) (indicator_nnreal_module_map_teichmuller (U i))
        = ∫ μ, ∑ i, (infimum_ratio_def n U A C m i : ℝ) * ((indicator_nnreal_module_map_teichmuller (U i) μ : ℝ) * indicator_nnreal_module_map_teichmuller (U i) μ) ∂inverse_measure_on_Ico p := by
          rw [integral_finsetSum _ hint]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_const_mul]
          rfl
      _ = ∫ μ, (cone_weighted_sum_def U (infimum_ratio_def n U A C) m μ : ℝ) * (μ.toNNReal : ℝ) ∂inverse_measure_on_Ico p :=
          integral_congr_ae (ae_of_all _ existence_special_eigenvector)
      _ = ∫ μ in support_interval p, (cone_weighted_sum_def U (infimum_ratio_def n U A C) m μ : ℝ) * (μ.toNNReal : ℝ) ∂inverse_measure_on_Ico p :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero house_zero_eq_zero_house_function_and_theta_polynomials).symm
      _ ≤ ∫ μ in support_interval p, ((A m μ : ℝ) - C m μ) * μ ∂inverse_measure_on_Ico p := by
          refine setIntegral_mono_on hf_int.integrableOn hg_int complex_structure_sq fun μ hμ => ?_
          have h := hμ
          rw [hW.1 p] at h
          have hs := partition_function_upper_bound_cone_partition_and_integral_bounds (n := n) (A := A) (C := C) hU.2.1 hpos m μ
          have hs' : (cone_weighted_sum_def U (infimum_ratio_def n U A C) m μ : ℝ) ≤ (A m μ : ℝ) - C m μ := by
            rw [← NNReal.coe_sub (hAC m μ hμ).1]
            exact_mod_cast hs
          rw [Real.coe_toNNReal _ (by linarith [h.1])]
          exact mul_le_mul_of_nonneg_right hs' (by linarith [h.1])
  calc (cone_construction_cone_partition_and_integral_bounds S n N' U A C E₁ E₂).digit_weighted_with_piecewise_gamma
      ≤ ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
          (infimum_ratio_def n U A C q.1 q.2 : ℝ) * (cone_normalized_average S n N' (U q.2) q.1 E₁ E₂).digit_weighted_with_piecewise_gamma := h1
    _ ≤ ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
          (infimum_ratio_def n U A C q.1 q.2 : ℝ) * inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller (U q.2)) (indicator_nnreal_module_map_teichmuller (U q.2)) := Finset.sum_le_sum h2
    _ = ∑ m ∈ Finset.range n, ∑ i, (infimum_ratio_def n U A C m i : ℝ) * inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller (U i)) (indicator_nnreal_module_map_teichmuller (U i)) :=
          Finset.sum_product _ _ _
    _ ≤ ∑ m ∈ Finset.range n, ∫ μ in support_interval p, ((A m μ : ℝ) - C m μ) * μ ∂inverse_measure_on_Ico p :=
          Finset.sum_le_sum fun m _ => h3 m

end additive_combinatorics_sieve.Cone.cone_partition_and_integral_bounds
