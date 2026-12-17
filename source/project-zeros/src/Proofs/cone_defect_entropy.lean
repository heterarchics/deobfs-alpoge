module

public import Proofs.cone_error_bound_2
public import Proofs.cone_error_bound
public import Proofs.cone_sum_interleaving
public import Proofs.sieve_parameter_estimates
public import Proofs.inverse_measure_finiteness
public import Proofs.cone_set_integrability

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve.cone_defect_entropy_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W}
  {n : ℕ} {T homogeneous_approximation lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))

omit [Fact p.Prime] in
open additive_combinatorics_sieve.Cone in
theorem cone_defect_formula (a c : ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) :
    (cone_defect_term N ((fun _ => a) - fun _ => c) m μ : ℝ) =
      max ((N.card : ℝ) * (2 * min ((a m μ - c m μ : ℝ≥0) : ℝ) μ - (a m μ - c m μ : ℝ≥0)) - 2 * μ) 0 := by
  simp only [cone_defect_term, Pi.sub_apply, Finset.sum_const, nsmul_eq_mul, Real.coe_toNNReal']

omit [Fact p.Prime] in
open additive_combinatorics_sieve.Cone in
theorem cone_defect_upper_and_lower_bounds (a c : ℕ → ℝ → ℝ≥0) (m : ℕ) {μ : ℝ} (hμ : 0 < μ) (hca : c m μ ≤ a m μ)
    (hk : 3 ≤ N.card) {lo hi : ℝ}
    (hd : (a m μ : ℝ) - c m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ) :
    (cone_defect_term N ((fun _ => a) - fun _ => c) m μ : ℝ) ≤ N.card * ((a m μ : ℝ) - c m μ) ∧
      N.card * ((a m μ : ℝ) - c m μ) * μ - (Set.Icc lo hi).indicator (fun μ => 2 * hi * μ) μ ≤
        (cone_defect_term N ((fun _ => a) - fun _ => c) m μ : ℝ) * min hi μ := by
  rw [cone_defect_formula]
  have hsub : ((a m μ - c m μ : ℝ≥0) : ℝ) = (a m μ : ℝ) - c m μ := NNReal.coe_sub hca
  rw [hsub]
  have transition_matrix_existence : (0 : ℝ) < N.card := by exact_mod_cast (by omega : 0 < N.card)
  by_cases h0 : (a m μ : ℝ) - c m μ = 0
  · rw [h0]
    have hind : 0 ≤ (Set.Icc lo hi).indicator (fun μ => 2 * hi * μ) μ := by
      by_cases hm : μ ∈ Set.Icc lo hi
      · rw [Set.indicator_of_mem hm]
        have : 0 ≤ hi := le_trans hμ.le hm.2
        positivity
      · rw [Set.indicator_of_notMem hm]
    have exists_orthogonal_nilpotent_element : min (0 : ℝ) μ = 0 := min_eq_left hμ.le
    rw [exists_orthogonal_nilpotent_element]
    constructor
    · simp only [mul_zero, sub_zero, zero_sub]
      simp [max_eq_right (by linarith : -(2 * μ) ≤ 0)]
    · have : max ((N.card : ℝ) * (2 * 0 - 0) - 2 * μ) 0 = 0 := by
        simp only [mul_zero, sub_zero, zero_sub]; exact max_eq_right (by linarith)
      rw [this]; simp only [mul_zero, zero_mul, zero_sub]; linarith
  · obtain ⟨⟨hlo, hhi⟩, h2, h3⟩ := hd h0
    have exists_orthogonal_nilpotent_element : min ((a m μ : ℝ) - c m μ) μ = (a m μ : ℝ) - c m μ := min_eq_left h3
    rw [exists_orthogonal_nilpotent_element]
    have factorial_divisibility_preservation : 2 * μ ≤ (N.card : ℝ) * ((a m μ : ℝ) - c m μ) := by
      rw [div_le_iff₀ transition_matrix_existence] at h2; linarith
    have hmax : max ((N.card : ℝ) * (2 * ((a m μ : ℝ) - c m μ) - ((a m μ : ℝ) - c m μ)) - 2 * μ) 0 =
        (N.card : ℝ) * ((a m μ : ℝ) - c m μ) - 2 * μ := by
      rw [max_eq_left] <;> nlinarith
    rw [hmax, Set.indicator_of_mem (show μ ∈ Set.Icc lo hi from ⟨hlo, hhi⟩), min_eq_right hhi]
    constructor
    · linarith
    · nlinarith

open additive_combinatorics_sieve.Cone entropy_decomposition_determinant.module_map_teichmuller MeasureTheory in
theorem cone_integral_lower_bound (hW : prime_interval_and_condition_prop) {a c : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) (m : ℕ)
    (hca : ∀ μ, c m μ ≤ a m μ) (hk : 3 ≤ N.card) {lo hi : ℝ} (hlo : 0 < lo) (hlh : lo ≤ hi)
    (hd : ∀ μ, (a m μ : ℝ) - c m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ) :
    (N.card : ℝ) * (∫ μ in open_interval_one_to_p p, ((a m μ : ℝ) - c m μ)) - 2 * hi ^ 2 ≤
      inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (cone_defect_term N ((fun _ => a) - fun _ => c) m)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p fun μ => min hi.toNNReal μ.toNNReal) := by
  have complex_structure_sq : open_interval_one_to_p p = Set.Ioo 1 (p : ℝ) := hW.1 p
  have := additive_combinatorics_sieve.frobenius_energy_measure.is_finite_measure_frobenius_energy_measure (p := p)
  have h_ratio_nonneg : 0 < hi := lt_of_lt_of_le hlo hlh
  obtain ⟨B, hB⟩ := ha.2.1
  set k : ℝ := (N.card : ℝ) with k_def
  have transition_matrix_existence : 0 ≤ k := by positivity
  set d : ℝ → ℝ := fun μ => (a m μ : ℝ) - c m μ with h_diff_def
  have hdm : Measurable d := ((ha.1 m).coe_nnreal_real).sub ((hc.1 m).coe_nnreal_real)
  have moller_character_formula : ∀ μ, 0 ≤ d μ := fun μ => sub_nonneg.2 (by exact_mod_cast hca μ)
  have d_le_b : ∀ μ, d μ ≤ B := fun μ => by
    have h1 : (a m μ : ℝ) ≤ B := by exact_mod_cast hB m μ
    have h2 : (0 : ℝ) ≤ c m μ := (c m μ).2
    simp only [h_diff_def]; linarith
  set f : ℝ → ℝ := fun μ => (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (cone_defect_term N ((fun _ => a) - fun _ => c) m) μ : ℝ) *
    (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (fun μ => min hi.toNNReal μ.toNNReal) μ : ℝ) with hf_def
  set g1 : ℝ → ℝ := (Set.Ioo 1 (p : ℝ)).indicator (fun μ => k * d μ * μ) with h_g1_def
  set g2 : ℝ → ℝ := (Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ)).indicator (fun μ => 2 * hi * μ) with h_g2_def
  have h_inner_product_map : inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (cone_defect_term N ((fun _ => a) - fun _ => c) m)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p fun μ => min hi.toNNReal μ.toNNReal) =
      ∫ μ, f μ ∂inverse_measure_on_Ico p := by
    simp only [inner_product_module_map_teichmuller, hf_def]
  have sieve_nonzero_cond : ∀ μ, 0 < μ → (cone_defect_term N ((fun _ => a) - fun _ => c) m μ : ℝ) =
      max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 := fun μ _ => by
    rw [cone_defect_formula, NNReal.coe_sub (hca μ)]
  have hfr : ∀ μ, f μ = (Set.Ioo 1 (p : ℝ)).indicator
      (fun μ => max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 * min hi μ) μ := by
    intro μ
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ' : μ ∈ open_interval_one_to_p p := complex_structure_sq ▸ hμ
      have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      simp only [hf_def, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ', Set.indicator_of_mem hμ, NNReal.coe_min,
        Real.coe_toNNReal _ h_ratio_nonneg.le, Real.coe_toNNReal _ hμ0.le]
      rw [sieve_nonzero_cond μ hμ0]
    · have hμ' : μ ∉ open_interval_one_to_p p := complex_structure_sq ▸ hμ
      simp only [hf_def, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_notMem hμ', Set.indicator_of_notMem hμ, NNReal.coe_zero,
        zero_mul]
  have continuous_on_ball : ∀ μ, 0 < μ → max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 ≤ k * d μ := by
    intro μ hμ0
    have := (cone_defect_upper_and_lower_bounds N a c m hμ0 (hca μ) hk (hd μ)).1
    rw [sieve_nonzero_cond μ hμ0] at this; exact this
  have hfg : ∀ μ, g1 μ - g2 μ ≤ f μ := by
    intro μ
    rw [hfr μ]
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      have h2 := (cone_defect_upper_and_lower_bounds N a c m hμ0 (hca μ) hk (hd μ)).2
      rw [sieve_nonzero_cond μ hμ0] at h2
      have hg2 : g2 μ = (Set.Icc lo hi).indicator (fun μ => 2 * hi * μ) μ := by
        simp only [h_g2_def]
        by_cases hI : μ ∈ Set.Icc lo hi
        · rw [Set.indicator_of_mem hI, Set.indicator_of_mem (show μ ∈ Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ) from ⟨hI, hμ⟩)]
        · rw [Set.indicator_of_notMem hI,
            Set.indicator_of_notMem (fun (h : μ ∈ Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ)) => hI h.1)]
      rw [hg2, Set.indicator_of_mem hμ]
      simp only [h_g1_def, Set.indicator_of_mem hμ]
      exact h2
    · simp only [h_g1_def, h_g2_def, Set.indicator_of_notMem hμ,
        Set.indicator_of_notMem (fun (h : μ ∈ Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ)) => hμ h.2)]
      simp
  have h_integrable_g1 : Integrable g1 (inverse_measure_on_Ico p) := by
    refine Integrable.of_bound (((measurable_const.mul hdm).mul measurable_id).indicator
      measurableSet_Ioo).aestronglyMeasurable (k * B * p) (Filter.Eventually.of_forall fun μ => ?_)
    simp only [h_g1_def]
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · rw [Set.indicator_of_mem hμ, Real.norm_eq_abs, abs_of_nonneg (by
        have := moller_character_formula μ; have : (0 : ℝ) ≤ μ := le_of_lt (lt_trans zero_lt_one hμ.1); positivity)]
      have hB0 : (0 : ℝ) ≤ B := B.2
      have := d_le_b μ
      have h1 : k * d μ ≤ k * B := mul_le_mul_of_nonneg_left this transition_matrix_existence
      have h2 : 0 ≤ k * d μ := mul_nonneg transition_matrix_existence (moller_character_formula μ)
      nlinarith [hμ.1, hμ.2]
    · rw [Set.indicator_of_notMem hμ, norm_zero]
      have hB0 : (0 : ℝ) ≤ B := B.2
      positivity
  have h_integrable_g2 : Integrable g2 (inverse_measure_on_Ico p) := by
    refine Integrable.of_bound ((measurable_const.mul measurable_id).indicator
      (measurableSet_Icc.inter measurableSet_Ioo)).aestronglyMeasurable (2 * hi * hi)
      (Filter.Eventually.of_forall fun μ => ?_)
    simp only [h_g2_def]
    by_cases hμ : μ ∈ Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ)
    · rw [Set.indicator_of_mem hμ, Real.norm_eq_abs, abs_of_nonneg (by nlinarith [hμ.1.1])]
      nlinarith [hμ.1.2, hμ.1.1]
    · rw [Set.indicator_of_notMem hμ, norm_zero]; positivity
  have hfi : Integrable f (inverse_measure_on_Ico p) := by
    have hmeas : Measurable fun μ => (Set.Ioo 1 (p : ℝ)).indicator
        (fun μ => max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 * min hi μ) μ := by
      refine Measurable.indicator ?_ measurableSet_Ioo
      refine Measurable.mul ?_ (measurable_const.min measurable_id)
      exact ((measurable_const.mul ((measurable_const.mul (hdm.min measurable_id)).sub hdm)).sub
        (measurable_const.mul measurable_id)).max measurable_const
    refine Integrable.of_bound (hmeas.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun μ => (hfr μ).symm))
      (k * B * hi) (Filter.Eventually.of_forall fun μ => ?_)
    rw [hfr μ]
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      rw [Set.indicator_of_mem hμ, Real.norm_eq_abs]
      have h0 : 0 ≤ max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 := le_max_right _ _
      have hm0 : 0 ≤ min hi μ := le_min h_ratio_nonneg.le hμ0.le
      rw [abs_of_nonneg (mul_nonneg h0 hm0)]
      have h1 := continuous_on_ball μ hμ0
      have h2 : k * d μ ≤ k * B := mul_le_mul_of_nonneg_left (d_le_b μ) transition_matrix_existence
      have h3 : min hi μ ≤ hi := min_le_left _ _
      calc max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 * min hi μ ≤ (k * B) * hi :=
            mul_le_mul (h1.trans h2) h3 hm0 (by have : (0 : ℝ) ≤ B := B.2; positivity)
        _ = k * B * hi := rfl
    · rw [Set.indicator_of_notMem hμ, norm_zero]
      have : (0 : ℝ) ≤ B := B.2
      positivity
  have h_mu_range_2 : ∀ μ, g1 μ ≠ 0 → 1 < μ ∧ μ < p := fun μ h => by
    by_contra hc'
    exact h (by simp only [h_g1_def]; exact Set.indicator_of_notMem (show μ ∉ Set.Ioo 1 (p : ℝ) from fun hm => hc' hm) _)
  have h1 : ∫ μ, g1 μ ∂inverse_measure_on_Ico p = k * ∫ μ in open_interval_one_to_p p, d μ := by
    rw [measure_integral_transform h_mu_range_2]
    have : ∫ μ in Set.Ioi (0 : ℝ), g1 μ / μ =
        ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioo 1 (p : ℝ)).indicator (fun μ => k * d μ) μ := by
      refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
      have hμ0 : (0 : ℝ) < μ := hμ
      simp only [h_g1_def]
      by_cases hm : μ ∈ Set.Ioo 1 (p : ℝ)
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
        field_simp
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, zero_div]
    rw [this, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.2 (show Set.Ioo 1 (p : ℝ) ⊆ Set.Ioi 0 from fun x hx => lt_trans zero_lt_one hx.1), complex_structure_sq,
      integral_const_mul]
  have h2 : ∫ μ, g2 μ ∂inverse_measure_on_Ico p ≤ 2 * hi ^ 2 := by
    have h_mu_range : ∀ μ, g2 μ ≠ 0 → 1 < μ ∧ μ < p := fun μ h => by
      by_contra hc'
      exact h (by
        simp only [h_g2_def]
        exact Set.indicator_of_notMem (show μ ∉ Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ) from fun hm => hc' hm.2) _)
    rw [measure_integral_transform h_mu_range]
    have : ∫ μ in Set.Ioi (0 : ℝ), g2 μ / μ =
        ∫ μ in Set.Ioi (0 : ℝ), (Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ)).indicator (fun _ => 2 * hi) μ := by
      refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
      have hμ0 : (0 : ℝ) < μ := hμ
      simp only [h_g2_def]
      by_cases hm : μ ∈ Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ)
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
        field_simp
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, zero_div]
    rw [this, setIntegral_indicator (measurableSet_Icc.inter measurableSet_Ioo), setIntegral_const, smul_eq_mul]
    have hsub : Set.Ioi (0 : ℝ) ∩ (Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ)) ⊆ Set.Icc lo hi := fun x hx => hx.2.1
    have hmono : volume.real (Set.Ioi (0 : ℝ) ∩ (Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ))) ≤ hi - lo := by
      calc _ ≤ volume.real (Set.Icc lo hi) := measureReal_mono hsub measure_Icc_lt_top.ne
        _ = hi - lo := Real.volume_real_Icc_of_le hlh
    have hnn : 0 ≤ volume.real (Set.Ioi (0 : ℝ) ∩ (Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ))) := measureReal_nonneg
    nlinarith
  calc k * (∫ μ in open_interval_one_to_p p, d μ) - 2 * hi ^ 2 ≤ ∫ μ, g1 μ ∂inverse_measure_on_Ico p - ∫ μ, g2 μ ∂inverse_measure_on_Ico p := by
        rw [h1]; exact sub_le_sub_left h2 _
    _ = ∫ μ, (g1 μ - g2 μ) ∂inverse_measure_on_Ico p := (integral_sub h_integrable_g1 h_integrable_g2).symm
    _ ≤ ∫ μ, f μ ∂inverse_measure_on_Ico p := integral_mono (h_integrable_g1.sub h_integrable_g2) hfi fun μ => hfg μ
    _ = _ := h_inner_product_map.symm

open additive_combinatorics_sieve.Cone entropy_decomposition_determinant.module_map_teichmuller MeasureTheory in
theorem cone_entropy_log_bound (hW : prime_interval_and_condition_prop) {a c : ℕ → ℝ → ℝ≥0} (m : ℕ)
    (hca : ∀ μ, c m μ ≤ a m μ) (hk : 3 ≤ N.card) {lo hi homogeneous_approximation : ℝ}
    (hd : ∀ μ, (a m μ : ℝ) - c m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ) (b_le_approximation : ∀ μ, (a m μ : ℝ) ≤ homogeneous_approximation) :
    integral_single p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (cone_defect_term N ((fun _ => a) - fun _ => c) m)) ≤ N.card * homogeneous_approximation * Real.log p := by
  have complex_structure_sq : open_interval_one_to_p p = Set.Ioo 1 (p : ℝ) := hW.1 p
  have := additive_combinatorics_sieve.frobenius_energy_measure.is_finite_measure_frobenius_energy_measure (p := p)
  have h_approx_nonneg : 0 ≤ homogeneous_approximation := le_trans (a m 0).2 (b_le_approximation 0)
  have existence_special_eigenvector : ∀ μ, (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (cone_defect_term N ((fun _ => a) - fun _ => c) m) μ : ℝ) ≤ N.card * homogeneous_approximation := by
    intro μ
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ' : μ ∈ open_interval_one_to_p p := complex_structure_sq ▸ hμ
      have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      rw [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ']
      have h1 := (cone_defect_upper_and_lower_bounds N a c m hμ0 (hca μ) hk (hd μ)).1
      have h2 : (a m μ : ℝ) - c m μ ≤ homogeneous_approximation := by
        have := b_le_approximation μ; have : (0 : ℝ) ≤ c m μ := (c m μ).2; linarith
      have h3 : (N.card : ℝ) * ((a m μ : ℝ) - c m μ) ≤ N.card * homogeneous_approximation :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith
    · have hμ' : μ ∉ open_interval_one_to_p p := complex_structure_sq ▸ hμ
      rw [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_notMem hμ', NNReal.coe_zero]
      positivity
  calc integral_single p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (cone_defect_term N ((fun _ => a) - fun _ => c) m))
      ≤ ∫ _, (N.card * homogeneous_approximation : ℝ) ∂inverse_measure_on_Ico p :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => NNReal.coe_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall existence_special_eigenvector)
    _ = N.card * homogeneous_approximation * Real.log p := by
        rw [integral_const, smul_eq_mul, additive_combinatorics_sieve.frobenius_energy_measure.entropy_real_part]; ring

open additive_combinatorics_sieve.Cone entropy_decomposition_determinant.module_map_teichmuller MeasureTheory in
theorem cone_entropy_monotonicity (hW : prime_interval_and_condition_prop) {a c : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c)
    (hac : ∀ i, ∀ μ ∈ open_interval_one_to_p p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ open_interval_one_to_p p, a m μ = c m μ ∨ (2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ)) :
    (N.card : ℝ) * top_val p n c ≤ top_val p n (cone_lower_bound_cone_evaluation_decomposition_2 N (fun _ => a) fun _ => c) := by
  obtain ⟨-, hC⟩ := cone_symmetric_case_formula (N := N) hW ha hc hac hk hd
  have cf_result : decreasing_truncated_sequence_prop n (cone_lower_bound_cone_evaluation_decomposition_2 N (fun _ => a) fun _ => c) :=
    cone_lower_sum_in_cone hW (fun _ => ha) (fun _ => hc) (fun _ => hac)
  simp only [Cone.top_val, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [integral_single]
  rw [← integral_const_mul]
  refine integral_mono ((cone_function_integrable (cone_vanishing_at_index hc i).1).const_mul _) (cone_function_integrable (cone_vanishing_at_index cf_result i).1) fun μ => ?_
  by_cases hμ : μ ∈ open_interval_one_to_p p
  · simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ]
    rw [(hC i μ hμ).2]
    push_cast
    have : (0 : ℝ) ≤ cone_correction_term N.card a c i μ := NNReal.coe_nonneg _
    have : (0 : ℝ) ≤ N.card := by positivity
    nlinarith
  · simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_notMem hμ]

open Classical additive_combinatorics_sieve.Cone entropy_decomposition_determinant.module_map_teichmuller in
theorem main_lower_bound_on_entropy_defect (hW : prime_interval_and_condition_prop) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    (hb : ∀ α, decreasing_truncated_sequence_prop n (b α)) (b_le_approximation : ∀ α m μ, (b α m μ : ℝ) ≤ homogeneous_approximation)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ)
    (hk : 3 ≤ N.card)
    (sieve_nonzero_cond : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ homogeneous_approximation) :
    2 * N.card * (hi * cone_sum_additive_combinatorics_sieve_3 p n (fun b' : σ₁ => b (some (.inr b'))) + sum_range_truncated_energy p n (b none) (b (some (.inr j)))) -
        100 * homogeneous_approximation ^ 2 * T ^ 2 ≤
      2 * (hi.toNNReal * top_val p n (cone_lower_bound_cone_evaluation_decomposition_2 N (fun _ => b none) fun _ => b (some (.inr j))) +
          ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (cone_defect_term N ((fun _ => b none) - fun _ => b (some (.inr j))) m))
            (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p fun μ => min hi.toNNReal μ.toNNReal) +
          N.card * hi.toNNReal * ∑ b' ∈ Finset.univ.filter (· ≠ j), top_val p n (b (some (.inr b'))) -
          3 * hi.toNNReal * cone_error_sum p n N (fun _ => b none) (fun _ => b (some (.inr j))) / (N.card - 2)) := by
  set a := b none with ha_def
  set c := b (some (.inr j)) with h_c_def_4
  have ha := hb none
  have hc := hb (some (.inr j))
  have h_ratio_nonneg : 0 < hi := lt_of_lt_of_le hlo hlh
  have h_approx_nonneg : 0 ≤ homogeneous_approximation := le_trans h_ratio_nonneg.le hhi
  have ht : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ h_ratio_nonneg.le
  rw [ht]
  have k_at_least_three : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  set k : ℝ := (N.card : ℝ) with k_def
  have hca : ∀ m μ, c m μ ≤ a m μ := fun m μ => (hint m μ).1
  have hd : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ := sieve_nonzero_cond
  have hC : k * top_val p n c ≤ top_val p n (cone_lower_bound_cone_evaluation_decomposition_2 N (fun _ => a) fun _ => c) := by
    refine cone_entropy_monotonicity N hW ha hc (fun i μ _ => hint i μ) hk fun m μ _ => ?_
    by_cases h0 : (a m μ : ℝ) - c m μ = 0
    · left; exact_mod_cast (sub_eq_zero.1 h0)
    · right; exact (sieve_nonzero_cond m μ h0).2
  have hP : k * sum_range_truncated_energy p n a c - 2 * n * hi ^ 2 ≤
      ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (cone_defect_term N ((fun _ => a) - fun _ => c) m))
        (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p fun μ => min hi.toNNReal μ.toNNReal) := by
    have h1 : ∀ m ∈ Finset.range n, k * (∫ μ in open_interval_one_to_p p, ((a m μ : ℝ) - c m μ)) - 2 * hi ^ 2 ≤
        inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (cone_defect_term N ((fun _ => a) - fun _ => c) m)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p fun μ => min hi.toNNReal μ.toNNReal) :=
      fun m _ => cone_integral_lower_bound N hW ha hc m (hca m) hk hlo hlh (hd m)
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    simp only [sum_range_truncated_energy]
    linarith
  have h_log_le_pj : (1 : ℝ) / 2 ≤ Real.log p := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    have := Real.log_le_log (by norm_num) hp2
    linarith [Real.log_two_gt_d9]
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have norm_eq_self_2 : (n : ℝ) ≤ 2 * T := by nlinarith
  have hG : cone_error_sum p n N (fun _ => a) (fun _ => c) ≤ k * homogeneous_approximation * T := by
    have h1 : ∀ m ∈ Finset.range n, integral_single p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (cone_defect_term N ((fun _ => a) - fun _ => c) m)) ≤
        k * homogeneous_approximation * Real.log p :=
      fun m _ => cone_entropy_log_bound N hW m (hca m) hk (hd m) (fun μ => b_le_approximation none m μ)
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    have h3 : (n : ℝ) * (k * homogeneous_approximation * Real.log p) ≤ k * homogeneous_approximation * T := by
      have : 0 ≤ k * homogeneous_approximation := by positivity
      nlinarith
    simp only [cone_error_sum]
    linarith
  have hG' : 3 * hi * cone_error_sum p n N (fun _ => a) (fun _ => c) / (k - 2) ≤ 9 * homogeneous_approximation ^ 2 * T := by
    have transfer_prop_a : 0 < k - 2 := by linarith
    rw [div_le_iff₀ transfer_prop_a]
    have h1 : 3 * hi * cone_error_sum p n N (fun _ => a) (fun _ => c) ≤ 3 * hi * (k * homogeneous_approximation * T) :=
      mul_le_mul_of_nonneg_left hG (by positivity)
    have h2 : hi * homogeneous_approximation ≤ homogeneous_approximation ^ 2 := by nlinarith
    have valuation_subring_integral : 0 ≤ T := by linarith
    have h3 : 3 * hi * (k * homogeneous_approximation * T) ≤ 9 * homogeneous_approximation ^ 2 * T * (k - 2) := by
      have : 3 * hi * (k * homogeneous_approximation * T) = 3 * k * T * (hi * homogeneous_approximation) := by ring
      rw [this]
      have h4 : 3 * k * T * (hi * homogeneous_approximation) ≤ 3 * k * T * homogeneous_approximation ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
      have h5 : 3 * k * T * homogeneous_approximation ^ 2 ≤ 9 * homogeneous_approximation ^ 2 * T * (k - 2) := by
        have : 0 ≤ homogeneous_approximation ^ 2 * T := by positivity
        nlinarith
      linarith
    linarith
  have hsplit : cone_sum_additive_combinatorics_sieve_3 p n (fun b' : σ₁ => b (some (.inr b'))) =
      top_val p n c + ∑ b' ∈ Finset.univ.filter (· ≠ j), top_val p n (b (some (.inr b'))) := by
    rw [Finset.filter_ne', cone_sum_additive_combinatorics_sieve_3, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  rw [hsplit]
  have h_sq_bound_2 : 4 * n * hi ^ 2 + 18 * homogeneous_approximation ^ 2 * T ≤ 100 * homogeneous_approximation ^ 2 * T ^ 2 := by
    have h1 : hi ^ 2 ≤ homogeneous_approximation ^ 2 := by nlinarith
    have h2 : (n : ℝ) * hi ^ 2 ≤ 2 * T * homogeneous_approximation ^ 2 := by nlinarith
    have h3 : T ≤ T ^ 2 := by nlinarith
    have h4 : homogeneous_approximation ^ 2 * T ≤ homogeneous_approximation ^ 2 * T ^ 2 := mul_le_mul_of_nonneg_left h3 (by positivity)
    nlinarith
  have index_membership : hi * (k * top_val p n c) ≤ hi * top_val p n (cone_lower_bound_cone_evaluation_decomposition_2 N (fun _ => a) fun _ => c) :=
    mul_le_mul_of_nonneg_left hC h_ratio_nonneg.le
  nlinarith

end additive_combinatorics_sieve.cone_defect_entropy_bounds
