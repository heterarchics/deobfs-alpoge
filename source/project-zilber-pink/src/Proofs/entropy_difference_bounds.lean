module
public import Proofs.cone_defect_entropy

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal

namespace additive_combinatorics_sieve.Field.entropy_difference_bound
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Cone MeasureTheory

variable {p : ℕ} [Fact p.Prime] {n : ℕ} (N : Finset (OnePoint (ZMod p)))

theorem entropy_difference_inequality (hW : prime_interval_and_condition_prop) {a c : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) (m : ℕ)
    (hca : ∀ μ, c m μ ≤ a m μ) (hk : 3 ≤ N.card) {poly_bounded_at : ℝ} (h_approx_nonneg : 0 ≤ poly_bounded_at) (t : ℝ≥0)
    (hd : ∀ μ, (a m μ : ℝ) - c m μ ≠ 0 → (0 ≤ μ ∧ μ ≤ poly_bounded_at) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ) :
    (N.card : ℝ) * inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p fun μ => a m μ - c m μ) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p fun μ => min t μ.toNNReal) -
        2 * t * poly_bounded_at ≤
      inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (cone_defect_term N ((fun _ => a) - fun _ => c) m)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p fun μ => min t μ.toNNReal) := by
  have complex_structure_sq : support_interval p = Set.Ioo 1 (p : ℝ) := hW.1 p
  have := additive_combinatorics_sieve.frobenius_energy_measure.is_finite_measure_frobenius_energy_measure (p := p)
  obtain ⟨B, hB⟩ := ha.2.1
  have h_zero_ne_k : (0 : ℝ) < N.card := by exact_mod_cast (by omega : 0 < N.card)
  set k : ℝ := (N.card : ℝ) with k_def
  have transition_matrix_existence : 0 ≤ k := h_zero_ne_k.le
  have height_of_finite_family_nonneg : (0 : ℝ) ≤ t := t.2
  have hB0 : (0 : ℝ) ≤ B := B.2
  set d : ℝ → ℝ := fun μ => (a m μ : ℝ) - c m μ with h_diff_def
  have hdm : Measurable d := ((ha.1 m).coe_nnreal_real).sub ((hc.1 m).coe_nnreal_real)
  have moller_character_formula : ∀ μ, 0 ≤ d μ := fun μ => sub_nonneg.2 (by exact_mod_cast hca μ)
  have d_le_b : ∀ μ, d μ ≤ B := fun μ => by
    have h1 : (a m μ : ℝ) ≤ B := by exact_mod_cast hB m μ
    have h2 : (0 : ℝ) ≤ c m μ := (c m μ).2
    simp only [h_diff_def]; linarith
  set f : ℝ → ℝ := fun μ => (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (cone_defect_term N ((fun _ => a) - fun _ => c) m) μ : ℝ) *
    (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (fun μ => min t μ.toNNReal) μ : ℝ) with hf_def
  set q : ℝ → ℝ := fun μ => (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (fun μ => a m μ - c m μ) μ : ℝ) *
    (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (fun μ => min t μ.toNNReal) μ : ℝ) with hq_def
  set g : ℝ → ℝ := (Set.Icc 0 poly_bounded_at ∩ Set.Ioo 1 (p : ℝ)).indicator (fun μ => 2 * (t : ℝ) * μ) with g_def
  have hpf : inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (cone_defect_term N ((fun _ => a) - fun _ => c) m)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p fun μ => min t μ.toNNReal) =
      ∫ μ, f μ ∂inverse_measure_on_Ico p := by simp only [inner_product_module_map_teichmuller, hf_def]
  have hpq : inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p fun μ => a m μ - c m μ) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p fun μ => min t μ.toNNReal) =
      ∫ μ, q μ ∂inverse_measure_on_Ico p := by simp only [inner_product_module_map_teichmuller, hq_def]
  have sieve_nonzero_cond : ∀ μ, (cone_defect_term N ((fun _ => a) - fun _ => c) m μ : ℝ) =
      max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 := fun μ => by
    rw [cone_defect_entropy_bounds.cone_defect_formula, NNReal.coe_sub (hca μ)]
  have hfr : ∀ μ, f μ = (Set.Ioo 1 (p : ℝ)).indicator
      (fun μ => max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 * min (t : ℝ) μ) μ := by
    intro μ
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ' : μ ∈ support_interval p := complex_structure_sq ▸ hμ
      have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      simp only [hf_def, additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_mem hμ', Set.indicator_of_mem hμ, NNReal.coe_min,
        Real.coe_toNNReal _ hμ0.le]
      rw [sieve_nonzero_cond μ]
    · have hμ' : μ ∉ support_interval p := complex_structure_sq ▸ hμ
      simp only [hf_def, additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_notMem hμ', Set.indicator_of_notMem hμ, NNReal.coe_zero,
        zero_mul]
  have hqr : ∀ μ, q μ = (Set.Ioo 1 (p : ℝ)).indicator (fun μ => d μ * min (t : ℝ) μ) μ := by
    intro μ
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ' : μ ∈ support_interval p := complex_structure_sq ▸ hμ
      have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      simp only [hq_def, h_diff_def, additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_mem hμ', Set.indicator_of_mem hμ, NNReal.coe_min,
        Real.coe_toNNReal _ hμ0.le, NNReal.coe_sub (hca μ)]
    · have hμ' : μ ∉ support_interval p := complex_structure_sq ▸ hμ
      simp only [hq_def, additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_notMem hμ', Set.indicator_of_notMem hμ, NNReal.coe_zero,
        zero_mul]
  have hfg : ∀ μ, k * q μ - g μ ≤ f μ := by
    intro μ
    rw [hfr μ, hqr μ]
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      rw [Set.indicator_of_mem hμ, Set.indicator_of_mem hμ]
      have hmt : min (t : ℝ) μ ≤ t := min_le_left _ _
      have hm0 : 0 ≤ min (t : ℝ) μ := le_min height_of_finite_family_nonneg hμ0.le
      have hg0 : 0 ≤ g μ := by
        simp only [g_def]
        exact Set.indicator_nonneg (fun x hx => mul_nonneg (mul_nonneg (by norm_num) height_of_finite_family_nonneg)
          (by linarith [hx.2.1])) μ
      by_cases h0 : d μ = 0
      · have h1 := mul_nonneg (le_max_right (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0) hm0
        have h2 : k * (d μ * min (t : ℝ) μ) = 0 := by rw [h0]; ring
        linarith
      · obtain ⟨⟨h_mu_property_2, hμB⟩, h2, h3⟩ := hd μ h0
        change 2 * μ / k ≤ d μ at h2
        change d μ ≤ μ at h3
        have factorial_divisibility_preservation : 2 * μ ≤ k * d μ := by
          rw [div_le_iff₀ h_zero_ne_k] at h2; linarith
        rw [min_eq_left h3, max_eq_left (by linarith)]
        have coeff_eval_eq : g μ = 2 * t * μ := by
          simp only [g_def]; exact Set.indicator_of_mem
            (show μ ∈ Set.Icc 0 poly_bounded_at ∩ Set.Ioo 1 (p : ℝ) from ⟨⟨h_mu_property_2, hμB⟩, hμ⟩) _
        rw [coeff_eval_eq]
        nlinarith [mul_le_mul_of_nonneg_left hmt hμ0.le]
    · rw [Set.indicator_of_notMem hμ, Set.indicator_of_notMem hμ]
      have hg : g μ = 0 := by
        simp only [g_def]; exact Set.indicator_of_notMem (fun hm => hμ hm.2) _
      rw [hg]; simp
  have exists_orthogonal_nilpotent_element : Measurable fun μ : ℝ => min (t : ℝ) μ := measurable_const.min measurable_id
  have hfi : Integrable f (inverse_measure_on_Ico p) := by
    have hmeas : Measurable fun μ => (Set.Ioo 1 (p : ℝ)).indicator
        (fun μ => max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 * min (t : ℝ) μ) μ := by
      refine Measurable.indicator ?_ measurableSet_Ioo
      refine Measurable.mul ?_ exists_orthogonal_nilpotent_element
      exact ((measurable_const.mul ((measurable_const.mul (hdm.min measurable_id)).sub hdm)).sub
        (measurable_const.mul measurable_id)).max measurable_const
    refine Integrable.of_bound
      (hmeas.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun μ => (hfr μ).symm))
      (k * B * t) (Filter.Eventually.of_forall fun μ => ?_)
    rw [hfr μ]
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      rw [Set.indicator_of_mem hμ, Real.norm_eq_abs]
      have h0 : 0 ≤ max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 := le_max_right _ _
      have hm0 : 0 ≤ min (t : ℝ) μ := le_min height_of_finite_family_nonneg hμ0.le
      rw [abs_of_nonneg (mul_nonneg h0 hm0)]
      have h1 : max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 ≤ k * B := by
        refine max_le ?_ (by positivity)
        have h2 : 2 * min (d μ) μ - d μ ≤ B := by
          have := d_le_b μ; have : min (d μ) μ ≤ d μ := min_le_left _ _
          linarith
        have := mul_le_mul_of_nonneg_left h2 transition_matrix_existence
        linarith
      exact mul_le_mul h1 (min_le_left _ _) hm0 (by positivity)
    · rw [Set.indicator_of_notMem hμ, norm_zero]; positivity
  have h_inv_ge_one : Integrable q (inverse_measure_on_Ico p) := by
    refine Integrable.of_bound ((((hdm.mul exists_orthogonal_nilpotent_element).indicator measurableSet_Ioo).aestronglyMeasurable).congr
      (Filter.Eventually.of_forall fun μ => (hqr μ).symm)) (B * t) (Filter.Eventually.of_forall fun μ => ?_)
    rw [hqr μ]
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      have hm0 : 0 ≤ min (t : ℝ) μ := le_min height_of_finite_family_nonneg hμ0.le
      rw [Set.indicator_of_mem hμ, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (moller_character_formula μ) hm0)]
      exact mul_le_mul (d_le_b μ) (min_le_left _ _) hm0 hB0
    · rw [Set.indicator_of_notMem hμ, norm_zero]; positivity
  have hgi : Integrable g (inverse_measure_on_Ico p) := by
    refine Integrable.of_bound ((measurable_const.mul measurable_id).indicator
      (measurableSet_Icc.inter measurableSet_Ioo)).aestronglyMeasurable (2 * t * poly_bounded_at)
      (Filter.Eventually.of_forall fun μ => ?_)
    simp only [g_def]
    by_cases hμ : μ ∈ Set.Icc 0 poly_bounded_at ∩ Set.Ioo 1 (p : ℝ)
    · rw [Set.indicator_of_mem hμ, Real.norm_eq_abs, abs_of_nonneg (by nlinarith [hμ.1.1])]
      nlinarith [hμ.1.2, hμ.1.1]
    · rw [Set.indicator_of_notMem hμ, norm_zero]; positivity
  have hg2 : ∫ μ, g μ ∂inverse_measure_on_Ico p ≤ 2 * t * poly_bounded_at := by
    have h_homogeneous_in_set : ∀ μ, g μ ≠ 0 → 1 < μ ∧ μ < p := fun μ kernel_nonzero => by
      by_contra hc'
      exact kernel_nonzero (by
        simp only [g_def]
        exact Set.indicator_of_notMem
          (show μ ∉ Set.Icc 0 poly_bounded_at ∩ Set.Ioo 1 (p : ℝ) from fun hm => hc' hm.2) _)
    rw [measure_integral_transform h_homogeneous_in_set]
    have : ∫ μ in Set.Ioi (0 : ℝ), g μ / μ =
        ∫ μ in Set.Ioi (0 : ℝ), (Set.Icc 0 poly_bounded_at ∩ Set.Ioo 1 (p : ℝ)).indicator (fun _ => 2 * (t : ℝ)) μ := by
      refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
      have hμ0 : (0 : ℝ) < μ := hμ
      simp only [g_def]
      by_cases hm : μ ∈ Set.Icc 0 poly_bounded_at ∩ Set.Ioo 1 (p : ℝ)
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
        field_simp
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, zero_div]
    rw [this, setIntegral_indicator (measurableSet_Icc.inter measurableSet_Ioo), setIntegral_const,
      smul_eq_mul]
    have hsub : Set.Ioi (0 : ℝ) ∩ (Set.Icc 0 poly_bounded_at ∩ Set.Ioo 1 (p : ℝ)) ⊆ Set.Icc 0 poly_bounded_at := fun x hx => hx.2.1
    have hmono : volume.real (Set.Ioi (0 : ℝ) ∩ (Set.Icc 0 poly_bounded_at ∩ Set.Ioo 1 (p : ℝ))) ≤ poly_bounded_at - 0 := by
      calc _ ≤ volume.real (Set.Icc 0 poly_bounded_at) := measureReal_mono hsub measure_Icc_lt_top.ne
        _ = poly_bounded_at - 0 := Real.volume_real_Icc_of_le h_approx_nonneg
    have hnn : 0 ≤ volume.real (Set.Ioi (0 : ℝ) ∩ (Set.Icc 0 poly_bounded_at ∩ Set.Ioo 1 (p : ℝ))) := measureReal_nonneg
    nlinarith
  have hmono : ∫ μ, (k * q μ - g μ) ∂inverse_measure_on_Ico p ≤ ∫ μ, f μ ∂inverse_measure_on_Ico p :=
    integral_mono ((h_inv_ge_one.const_mul k).sub hgi) hfi fun μ => hfg μ
  rw [integral_sub (h_inv_ge_one.const_mul k) hgi, integral_const_mul] at hmono
  rw [hpf, hpq]
  linarith

end additive_combinatorics_sieve.Field.entropy_difference_bound

namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Cone

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {T poly_bounded_at : ℝ}

theorem main_entropy_bound_with_error (hW : prime_interval_and_condition_prop) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) {a c : ℕ → ℝ → ℝ≥0}
    (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) (term_odarjv : ∀ m μ, (a m μ : ℝ) ≤ poly_bounded_at)
    (hsupp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (N : Finset (OnePoint (ZMod p))) (hk : 3 ≤ N.card)
    (sieve_nonzero_cond : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 →
      μ ≤ poly_bounded_at ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ poly_bounded_at) :
    N.card * (t * lift_sum_formula p n c + ∑ m ∈ Finset.range n,
        inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p fun μ => a m μ - c m μ) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p fun μ => min t μ.toNNReal)) - 50 * poly_bounded_at ^ 2 * T ^ 2 ≤
      t * lift_sum_formula p n (cone_lower_bound_cone_evaluation_decomposition_2 N (fun _ => a) fun _ => c) +
        ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (cone_defect_term N ((fun _ => a) - fun _ => c) m))
          (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p fun μ => min t μ.toNNReal) -
        3 * t * cone_error_sum p n N (fun _ => a) (fun _ => c) / (N.card - 2) := by
  have k_at_least_three : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  set k : ℝ := (N.card : ℝ) with k_def
  have hca : ∀ m μ, c m μ ≤ a m μ := fun m μ => (hint m μ).1
  have h_approx_nonneg : 0 ≤ poly_bounded_at := le_trans (a 0 0).2 (term_odarjv 0 0)
  have height_of_finite_family_nonneg : (0 : ℝ) ≤ t := t.2
  have hd : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 → (0 ≤ μ ∧ μ ≤ poly_bounded_at) ∧ 2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ := by
    intro m μ h0
    obtain ⟨h1, h2, h3⟩ := sieve_nonzero_cond m μ h0
    have h4 : (0 : ℝ) ≤ (a m μ : ℝ) - c m μ := sub_nonneg.2 (by exact_mod_cast hca m μ)
    exact ⟨⟨le_trans h4 h3, h1⟩, h2, h3⟩
  have hC : k * lift_sum_formula p n c ≤ lift_sum_formula p n (cone_lower_bound_cone_evaluation_decomposition_2 N (fun _ => a) fun _ => c) := by
    refine cone_defect_entropy_bounds.cone_entropy_monotonicity N hW ha hc (fun i μ _ => hint i μ) hk fun m μ _ => ?_
    by_cases h0 : (a m μ : ℝ) - c m μ = 0
    · left; exact_mod_cast (sub_eq_zero.1 h0)
    · right; exact (sieve_nonzero_cond m μ h0).2
  have top_val_eq : (t : ℝ) * (k * lift_sum_formula p n c) ≤ t * lift_sum_formula p n (cone_lower_bound_cone_evaluation_decomposition_2 N (fun _ => a) fun _ => c) :=
    mul_le_mul_of_nonneg_left hC height_of_finite_family_nonneg
  have hP : k * ∑ m ∈ Finset.range n,
        inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p fun μ => a m μ - c m μ) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p fun μ => min t μ.toNNReal) - 2 * n * t * poly_bounded_at ≤
      ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (cone_defect_term N ((fun _ => a) - fun _ => c) m))
        (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p fun μ => min t μ.toNNReal) := by
    have h1 : ∀ m ∈ Finset.range n,
        k * inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p fun μ => a m μ - c m μ) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p fun μ => min t μ.toNNReal) - 2 * t * poly_bounded_at ≤
          inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (cone_defect_term N ((fun _ => a) - fun _ => c) m)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p fun μ => min t μ.toNNReal) :=
      fun m _ => entropy_difference_bound.entropy_difference_inequality N hW ha hc m (hca m) hk h_approx_nonneg t (hd m)
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    linarith
  have h_log_le_pj : (1 : ℝ) / 2 ≤ Real.log p := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    have := Real.log_le_log (by norm_num) hp2
    linarith [Real.log_two_gt_d9]
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have norm_eq_self_2 : (n : ℝ) ≤ 2 * T := by nlinarith
  have hG : cone_error_sum p n N (fun _ => a) (fun _ => c) ≤ k * poly_bounded_at * T := by
    have h1 : ∀ m ∈ Finset.range n, integral_single p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (cone_defect_term N ((fun _ => a) - fun _ => c) m)) ≤
        k * poly_bounded_at * Real.log p :=
      fun m _ => cone_defect_entropy_bounds.cone_entropy_log_bound N hW m (hca m) hk (hd m) (fun μ => term_odarjv m μ)
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    have h3 : (n : ℝ) * (k * poly_bounded_at * Real.log p) ≤ k * poly_bounded_at * T := by
      have : 0 ≤ k * poly_bounded_at := by positivity
      nlinarith
    simp only [cone_error_sum]
    linarith
  have hG' : 3 * t * cone_error_sum p n N (fun _ => a) (fun _ => c) / (k - 2) ≤ 9 * poly_bounded_at ^ 2 * T := by
    have transfer_prop_a : 0 < k - 2 := by linarith
    rw [div_le_iff₀ transfer_prop_a]
    have h1 : 3 * (t : ℝ) * cone_error_sum p n N (fun _ => a) (fun _ => c) ≤ 3 * t * (k * poly_bounded_at * T) :=
      mul_le_mul_of_nonneg_left hG (by positivity)
    have h2 : (t : ℝ) * poly_bounded_at ≤ poly_bounded_at ^ 2 := by nlinarith
    have valuation_subring_integral : 0 ≤ T := by linarith
    have h3 : 3 * (t : ℝ) * (k * poly_bounded_at * T) ≤ 9 * poly_bounded_at ^ 2 * T * (k - 2) := by
      have : 3 * (t : ℝ) * (k * poly_bounded_at * T) = 3 * k * T * (t * poly_bounded_at) := by ring
      rw [this]
      have h4 : 3 * k * T * ((t : ℝ) * poly_bounded_at) ≤ 3 * k * T * poly_bounded_at ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      have h5 : 3 * k * T * poly_bounded_at ^ 2 ≤ 9 * poly_bounded_at ^ 2 * T * (k - 2) := by
        have : 0 ≤ poly_bounded_at ^ 2 * T := by positivity
        nlinarith
      linarith
    linarith
  have hnB : 2 * n * t * poly_bounded_at ≤ 4 * poly_bounded_at ^ 2 * T := by
    have h1 : (t : ℝ) * poly_bounded_at ≤ poly_bounded_at ^ 2 := by nlinarith
    have h2 : 2 * (n : ℝ) * ((t : ℝ) * poly_bounded_at) ≤ 2 * n * poly_bounded_at ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 2 * (n : ℝ) * poly_bounded_at ^ 2 ≤ 2 * (2 * T) * poly_bounded_at ^ 2 := by
      have : 0 ≤ poly_bounded_at ^ 2 := by positivity
      nlinarith
    nlinarith
  have h_indep_family_2 : 13 * poly_bounded_at ^ 2 * T ≤ 50 * poly_bounded_at ^ 2 * T ^ 2 := by
    have : 0 ≤ poly_bounded_at ^ 2 := by positivity
    have : T ≤ T ^ 2 := by nlinarith
    nlinarith
  linarith

end additive_combinatorics_sieve.Field
