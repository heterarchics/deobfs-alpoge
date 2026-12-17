module
public import Proofs.height_sieve_scaling

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.global_zeta_properties.weighted_sum_variance
open additive_combinatorics_sieve additive_combinatorics_sieve.Cone entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem weighted_sum_variance_bound_weighted_sum_variance {a c : ℕ → ℝ → ℝ≥0} (hca : ∀ m, ∀ μ ∈ open_interval_one_to_p p, c m μ ≤ a m μ) {lo hi : ℝ≥0} (hlo : 1 ≤ lo)
    (hhi : (hi : ℝ) ≤ 19 / 10 * lo) (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi) {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ 2 * cross_sum_p_adic p n (cone_correction_term k a c) (cone_correction_term k a c) ≤ n * hi ^ 2 * Real.log 2 := by
  haveI : IsFiniteMeasure (inverse_measure_on_Ico p) := entropy_decomposition_determinant.module_map_teichmuller.orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.cone_measure_is_finite
  have transition_matrix_existence : (0 : ℝ) < k := by exact_mod_cast hk
  have h_lo_nonneg_2 : (0 : ℝ) < lo := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hlo)
  have h_lo_le_one : (1 : ℝ) ≤ lo := by exact_mod_cast hlo
  have hm : inverse_measure_on_Ico p (Set.Icc (lo : ℝ) hi) ≤ ENNReal.ofReal (Real.log 2) := by
    unfold inverse_measure_on_Ico
    rw [withDensity_apply _ measurableSet_Icc]
    have hint : IntegrableOn (fun μ : ℝ => μ⁻¹) (Set.Icc (lo : ℝ) hi) :=
      (continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc (lo : ℝ) hi) =>
        (ne_of_gt (by linarith [hμ.1]))).integrableOn_Icc
    calc ∫⁻ μ in Set.Icc (lo : ℝ) hi, ENNReal.ofReal μ⁻¹ ∂volume.restrict (Set.Ico (1 : ℝ) p)
        ≤ ∫⁻ μ in Set.Icc (lo : ℝ) hi, ENNReal.ofReal μ⁻¹ :=
          lintegral_mono' (Measure.restrict_mono subset_rfl Measure.restrict_le_self) le_rfl
      _ = ENNReal.ofReal (∫ μ in Set.Icc (lo : ℝ) hi, μ⁻¹) := by
          rw [ofReal_integral_eq_lintegral_ofReal hint]
          refine (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
          exact inv_nonneg.2 (by linarith [hμ.1])
      _ ≤ ENNReal.ofReal (Real.log 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rcases le_or_gt (lo : ℝ) hi with hle | hlt
          · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
              integral_inv_of_pos h_lo_nonneg_2 (by linarith)]
            refine Real.log_le_log (div_pos (by linarith) h_lo_nonneg_2) ?_
            rw [div_le_iff₀ h_lo_nonneg_2]
            linarith
          · rw [Set.Icc_eq_empty (not_le.2 hlt), Measure.restrict_empty, integral_zero_measure]
            exact Real.log_nonneg (by norm_num)
  have h_m_le_n_3 : (inverse_measure_on_Ico p).real (Set.Icc (lo : ℝ) hi) ≤ Real.log 2 :=
    ENNReal.toReal_le_of_le_ofReal (Real.log_nonneg (by norm_num)) hm
  unfold cross_sum_p_adic
  rw [Finset.mul_sum]
  have hn : (n : ℝ) * hi ^ 2 * Real.log 2 = ∑ _i ∈ Finset.range n, ((hi : ℝ) ^ 2 * Real.log 2) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [hn]
  refine Finset.sum_le_sum fun i _ => ?_
  set t := cone_correction_term k a c i with ht
  have existence_special_eigenvector : ∀ μ, (k : ℝ) ^ 2 * ((step_indicator_diff_orthogonal_pair_lattice_steps p t μ : ℝ) * (step_indicator_diff_orthogonal_pair_lattice_steps p t μ : ℝ)) ≤
      (Set.Icc (lo : ℝ) hi).indicator (fun _ => (hi : ℝ) ^ 2) μ := by
    intro μ
    have h_indep_gen : 0 ≤ (Set.Icc (lo : ℝ) hi).indicator (fun _ => (hi : ℝ) ^ 2) μ :=
      Set.indicator_nonneg (fun _ _ => sq_nonneg _) μ
    by_cases complex_structure_sq : μ ∈ open_interval_one_to_p p
    · have hμ := additive_combinatorics_sieve.Cone.cone_defect_term_and_discrepancy.cone_element_positive complex_structure_sq
      have h_k_g_snd : step_indicator_diff_orthogonal_pair_lattice_steps p t μ = t μ := Set.indicator_of_mem complex_structure_sq _
      rw [h_k_g_snd]
      by_cases hac : a i μ = c i μ
      · have h0 : t μ = 0 := by simp only [ht, cone_correction_term, hac, if_true]
        simp [h0, h_indep_gen]
      · have h1 : (t μ : ℝ) = μ / k := by
          simp only [ht, cone_correction_term, hac, if_false, NNReal.coe_div, NNReal.coe_natCast,
            Real.coe_toNNReal μ hμ.le]
        have ha0 : a i μ ≠ 0 := by
          intro h0
          have := hca i μ complex_structure_sq
          rw [h0, nonpos_iff_eq_zero] at this
          exact hac (h0.trans this.symm)
        obtain ⟨hl, hh⟩ := hsupp i μ ha0
        rw [Set.indicator_of_mem (show μ ∈ Set.Icc (lo : ℝ) hi from ⟨hl, hh⟩), h1]
        have : (k : ℝ) ^ 2 * (μ / k * (μ / k)) = μ ^ 2 := by field_simp
        rw [this]
        exact pow_le_pow_left₀ hμ.le hh 2
    · have h_k_g_snd : step_indicator_diff_orthogonal_pair_lattice_steps p t μ = 0 := Set.indicator_of_notMem complex_structure_sq _
      simp [h_k_g_snd, h_indep_gen]
  unfold inner_product_module_map_teichmuller
  rw [← integral_const_mul]
  calc ∫ μ, (k : ℝ) ^ 2 * ((step_indicator_diff_orthogonal_pair_lattice_steps p t μ : ℝ) * (step_indicator_diff_orthogonal_pair_lattice_steps p t μ : ℝ)) ∂inverse_measure_on_Ico p
      ≤ ∫ μ, (Set.Icc (lo : ℝ) hi).indicator (fun _ => (hi : ℝ) ^ 2) μ ∂inverse_measure_on_Ico p := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity)
          ((integrable_const _).indicator measurableSet_Icc) (Filter.Eventually.of_forall existence_special_eigenvector)
    _ = (inverse_measure_on_Ico p).real (Set.Icc (lo : ℝ) hi) * (hi : ℝ) ^ 2 := by
        rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul]
    _ ≤ (hi : ℝ) ^ 2 * Real.log 2 := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left h_m_le_n_3 (sq_nonneg _)

end spectral_character_approximation.global_zeta_properties.weighted_sum_variance
