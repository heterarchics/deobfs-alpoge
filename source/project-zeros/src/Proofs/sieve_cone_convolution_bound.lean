module

public import Proofs.slice_truncation_counting
public import Proofs.exponential_interval_sum
public import Proofs.weight_element_slicing
public import Proofs.add_circle_log_map

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

open additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section data_structure_indexed_norm_entropy_fiber

variable {N k M : ℕ} (f : Fin N → ℤ → ℕ) {β₀ h η : ℝ}

theorem measurable_sieve_cone_convolution_main_constructions (P : grid_function_type) (h η : ℝ) (j : ℕ) : Measurable (grid_function_type.iterative_join P h η j) := by
  unfold grid_function_type.iterative_join
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  have hg : Measurable fun μ : ℝ => Real.log (μ / h) / η :=
    (Real.measurable_log.comp (measurable_id.div_const h)).div_const η
  exact (measurable_from_top (f := fun z : ℤ => P j (z - 1))).comp (Int.measurable_ceil.comp hg)

theorem measurable_slice {r : ℕ} (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) (D : ℕ) (Θ : ℝ) (α j : ℕ) :
    Measurable (slice D Θ (combined_weight_element_with_hbar (n := k) f h η r h β i) α j) := by
  have hc : Measurable (weight_function_sum_over_finite (n := k) f h η β.1 j) := by
    have : weight_function_sum_over_finite (n := k) f h η β.1 j = fun μ => ∑ k' : Fin k, grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved fun k'' => f β.1 k'' - k') h η j μ := by
      funext μ
      simp [weight_function_sum_over_finite, Finset.sum_apply]
    rw [this]
    exact Finset.measurable_sum _ fun k' _ => measurable_sieve_cone_convolution_main_constructions _ _ _ _
  have hb : Measurable (weight_function_for_triple f h η β j) := measurable_sieve_cone_convolution_main_constructions _ _ _ _
  have h_deg : Measurable fun μ : ℝ => ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * cone_evaluation_bounds.density_x r i).toNNReal := by
    fun_prop
  have height_bound_bilinear : Measurable (combined_weight_element_with_hbar (n := k) f h η r h β i j) := by
    show Measurable fun μ => weight_function_sum_over_finite (n := k) f h η β.1 j μ +
      ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * cone_evaluation_bounds.density_x r i).toNNReal * weight_function_for_triple f h η β j μ
    exact hc.add (h_deg.mul hb)
  unfold slice
  exact measurable_const.min (measurable_real_toNNReal.comp
    (((measurable_const.mul (measurable_coe_nnreal_real.comp height_bound_bilinear)).div_const Θ).sub_const _))

theorem slice_le_one (D : ℕ) (Θ : ℝ) (a : ℕ → ℝ → ℝ≥0) (α j : ℕ) (μ : ℝ) : (slice D Θ a α j μ : ℝ) ≤ 1 := by
  unfold slice
  exact_mod_cast min_le_left _ _

theorem bounded_by_one_sieve_cone_convolution_main_constructions (g : ℤ → ℕ) (h η : ℝ) (j : ℕ) (μ : ℝ) :
    (grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved g) h η j μ : ℝ) ≤ 1 := by
  unfold grid_function_type.iterative_join grid_function_type.exists_J_prime_halved
  split_ifs <;> simp

theorem real_log_integral_bound (p : ℕ) [Fact p.Prime] (hh : 0 < h) (hβ : 0 ≤ β₀) :
    (inverse_measure_on_Ico p).real (Set.Ioc h (h * Real.exp β₀)) ≤ β₀ := by
  have hsub : Set.Ioc h (h * Real.exp β₀) ⊆ Real.log ⁻¹' Set.Ioc (Real.log h) (Real.log h + β₀) := by
    intro μ hμ
    have hμ0 : 0 < μ := hh.trans hμ.1
    refine ⟨Real.log_lt_log hh hμ.1, ?_⟩
    calc Real.log μ ≤ Real.log (h * Real.exp β₀) := Real.log_le_log hμ0 hμ.2
      _ = Real.log h + β₀ := by rw [Real.log_mul hh.ne' (Real.exp_pos _).ne', Real.log_exp]
  have is_unit_preserved_under_ring_map : inverse_measure_on_Ico p (Real.log ⁻¹' Set.Ioc (Real.log h) (Real.log h + β₀)) ≤ ENNReal.ofReal β₀ := by
    rw [← Measure.map_apply Real.measurable_log measurableSet_Ioc, entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_homomorphism_construction.log_pushforward_of_Ico (p := p)]
    calc (volume.restrict (Set.Ico 0 (0 + Real.log p))) (Set.Ioc (Real.log h) (Real.log h + β₀))
        ≤ volume (Set.Ioc (Real.log h) (Real.log h + β₀)) := Measure.restrict_apply_le _ _
      _ = ENNReal.ofReal β₀ := by rw [Real.volume_Ioc]; ring_nf
  have h1 : inverse_measure_on_Ico p (Set.Ioc h (h * Real.exp β₀)) ≤ ENNReal.ofReal β₀ := (measure_mono hsub).trans is_unit_preserved_under_ring_map
  rw [Measure.real]
  exact ENNReal.toReal_le_of_le_ofReal hβ h1

theorem measure_bound_on_interval_sieve_cone_convolution_main_constructions (p : ℕ) [Fact p.Prime] (hh : 0 < h) (hβ₀ : β₀ ≤ 1 / 100) :
    (inverse_measure_on_Ico p).real (Set.Ioc h (h * Real.exp β₀)) ≤ 1 / 100 := by
  rcases le_or_gt 0 β₀ with hβ | hβ
  · exact (real_log_integral_bound p hh hβ).trans hβ₀
  · have hW : Set.Ioc h (h * Real.exp β₀) = ∅ := by
      refine Set.Ioc_eq_empty fun hlt => ?_
      have : Real.exp β₀ < 1 := (Real.exp_lt_exp.2 hβ).trans_eq Real.exp_zero
      nlinarith
    rw [hW]
    simp

theorem cone_sum_bound_and_property (h_ball_bound_2 : ∀ t, bounded_frequency_condition_spectral_character_approximation β₀ η k (f t)) (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h)
    (hη : 0 < η) {r : ℕ} (hr : r = 50 * k) (hk : 1 ≤ k) (β : Fin N × Fin k × Fin M) (i : Fin (r + 1))
    {D : ℕ} (hD : 0 < D) (generic_point_support : η ≤ 1 / D) (p n : ℕ) [Fact p.Prime] (main_result_q_submodule_and_formal_series : k ≤ n) :
    ∑ α ∈ Finset.range D, additive_combinatorics_sieve.Cone.defect_log p n (slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α)
        (grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved (count_active_slices (slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α) h η n)) h η) ≤
      4 * k ∧
    ∀ α, bounded_frequency_condition_spectral_character_approximation β₀ η k (count_active_slices (slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α) h η n) := by
  refine ⟨?_, fun α => weight_element_slicing.sliced_function_satisfies_property f h_ball_bound_2 hβ₀ hh hη hr hk β i hD generic_point_support n main_result_q_submodule_and_formal_series α⟩
  classical
  have complex_structure_sq : MeasurableSet (entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p) := by unfold entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p; exact measurableSet_Ioo
  let F : ℕ → ℕ → ℝ → ℝ := fun α j μ =>
    ((additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p ((slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α) j) μ : ℝ) -
      (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved (count_active_slices (slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α) h η n)) h η j) μ : ℝ)) ^ 2
  have h_k_g_snd : ∀ (g : ℝ → ℝ≥0) (μ : ℝ), (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g μ : ℝ) = if μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p then (g μ : ℝ) else 0 := by
    intro g μ
    by_cases hμ : μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p <;> simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator, hμ]
  have spectrum_map_composition_2 : ∀ α j μ, 0 ≤ F α j μ ∧ F α j μ ≤ 1 := by
    intro α j μ
    have ha := slice_le_one D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α j μ
    have hb := bounded_by_one_sieve_cone_convolution_main_constructions (count_active_slices (slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α) h η n) h η j μ
    have ha0 : (0 : ℝ) ≤ ((slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α) j μ : ℝ) := NNReal.coe_nonneg _
    have corollary_Q : (0 : ℝ) ≤ (grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved (count_active_slices (slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) := NNReal.coe_nonneg _
    refine ⟨sq_nonneg _, ?_⟩
    simp only [F, h_k_g_snd]
    split_ifs <;> nlinarith
  have h_measurable_30 : ∀ α j, Measurable (F α j) := by
    intro α j
    have h1 := ((measurable_slice (h := h) (η := η) f β i D (64 * k) α j).indicator complex_structure_sq)
    have h2 := ((measurable_sieve_cone_convolution_main_constructions (grid_function_type.exists_J_prime_halved (count_active_slices (slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α) h η n)) h η j).indicator complex_structure_sq)
    exact ((measurable_coe_nnreal_real.comp h1).sub (measurable_coe_nnreal_real.comp h2)).pow_const 2
  have h_is_integral_6 : ∀ α j, Integrable (F α j) (inverse_measure_on_Ico p) := fun α j =>
    Integrable.mono' (integrable_const (1 : ℝ)) (h_measurable_30 α j).aestronglyMeasurable
      (Filter.Eventually.of_forall fun μ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (spectrum_map_composition_2 α j μ).1]; exact (spectrum_map_composition_2 α j μ).2)
  have existence_special_eigenvector : ∀ j, j < n → ∀ μ, ∑ α ∈ Finset.range D, F α j μ ≤
      2 * (if j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀) then 1 else 0) := by
    intro j hj μ
    refine le_trans (Finset.sum_le_sum fun α _ => ?_) (weight_element_slicing.slice_approximation_error_bound f h_ball_bound_2 hβ₀ hh hη hr hk β i hD generic_point_support n main_result_q_submodule_and_formal_series hj μ)
    simp only [F, h_k_g_snd]
    split_ifs
    · exact le_rfl
    · simp only [sub_zero, zero_pow two_ne_zero]; exact sq_nonneg _
  have hW := measure_bound_on_interval_sieve_cone_convolution_main_constructions (h := h) (β₀ := β₀) p hh hβ₀
  have forall_number_field : ∀ j, j < n → ∫ μ, (∑ α ∈ Finset.range D, F α j μ) ∂inverse_measure_on_Ico p ≤
      (if j < k then 1 else 0) * (2 / 100) := by
    intro j hj
    have hg : (fun μ => 2 * (if j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀) then (1 : ℝ) else 0)) =
        if j < k then (Set.Ioc h (h * Real.exp β₀)).indicator (fun _ => (2 : ℝ)) else 0 := by
      funext μ
      by_cases hjk : j < k <;> by_cases hμ : μ ∈ Set.Ioc h (h * Real.exp β₀) <;> simp [hjk, hμ, Set.indicator]
    have h_integrable_product : Integrable (fun μ => 2 * (if j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀) then (1 : ℝ) else 0))
        (inverse_measure_on_Ico p) := by
      rw [hg]
      split_ifs
      · exact (integrable_const (2 : ℝ)).indicator measurableSet_Ioc
      · exact integrable_zero _ _ _
    refine (integral_mono (integrable_finset_sum _ fun α _ => h_is_integral_6 α j) h_integrable_product (existence_special_eigenvector j hj)).trans ?_
    rw [hg]
    split_ifs
    · rw [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul]
      nlinarith
    · simp
  calc ∑ α ∈ Finset.range D, additive_combinatorics_sieve.Cone.defect_log p n (slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α)
          (grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved (count_active_slices (slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α) h η n)) h η)
        = ∑ j ∈ Finset.range n, ∫ μ, (∑ α ∈ Finset.range D, F α j μ) ∂inverse_measure_on_Ico p := by
          simp only [additive_combinatorics_sieve.Cone.defect_log]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_finset_sum _ fun α _ => h_is_integral_6 α j]
          rfl
      _ ≤ ∑ j ∈ Finset.range n, (if j < k then 1 else 0) * (2 / 100 : ℝ) :=
          Finset.sum_le_sum fun j hj => forall_number_field j (Finset.mem_range.1 hj)
      _ = ((Finset.range n).filter (· < k)).card * (2 / 100 : ℝ) := by
          rw [← Finset.sum_mul, Finset.sum_boole]
      _ ≤ k * (2 / 100 : ℝ) := by
          gcongr
          exact (Finset.card_le_card (t := Finset.range k) fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; exact hj.2).trans (Finset.card_range k).le
      _ ≤ 4 * k := by have : (0 : ℝ) ≤ k := Nat.cast_nonneg _; linarith

theorem exp_interval_algebraic_identity (hh : 0 < h) (t : ℝ) : (h * Real.exp β₀ - h) * (t * 2 / h) = t * (2 * (Real.exp β₀ - 1)) := by
  field_simp

theorem sum_bound_via_wt_function (h_ball_bound_2 : ∀ t, bounded_frequency_condition_spectral_character_approximation β₀ η k (f t)) (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h)
    (hη : 0 < η) {r : ℕ} (hr : r = 50 * k) (hk : 1 ≤ k) (β : Fin N × Fin k × Fin M) (i : Fin (r + 1))
    {D : ℕ} (hD : 0 < D) (generic_point_support : η ≤ 1 / D) (n : ℕ) (main_result_q_submodule_and_formal_series : k ≤ n) :
    ∑ α ∈ Finset.range D, integrated_slice_sum (slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α) h β₀ n ≤
      ∑ α ∈ Finset.range D,
        grid_function_type.wt (grid_function_type.exists_J_prime_halved (count_active_slices (slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α) h η n)) η n 0
          (ceil_beta_over_eta β₀ η) + 4 * k := by
  classical
  have wt_nonneg : ∀ α, 0 ≤ grid_function_type.wt (grid_function_type.exists_J_prime_halved (count_active_slices (slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α) h η n)) η n 0 (ceil_beta_over_eta β₀ η) := by
    intro α
    unfold grid_function_type.wt
    refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k' _ => mul_nonneg (NNReal.coe_nonneg _) ?_
    have : Real.exp (k' * η) ≤ Real.exp ((k' + 1) * η) := Real.exp_le_exp.2 (by nlinarith)
    linarith
  have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  rcases le_or_gt β₀ 0 with hβ | hβ
  · have hW : Set.Ioc h (h * Real.exp β₀) = ∅ := by
      refine Set.Ioc_eq_empty fun hlt => ?_
      have : Real.exp β₀ ≤ 1 := (Real.exp_le_exp.2 hβ).trans_eq Real.exp_zero
      nlinarith
    have h0 : ∀ α, integrated_slice_sum (slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α) h β₀ n = 0 := fun α => by simp [integrated_slice_sum, hW]
    simp only [h0, Finset.sum_const_zero]
    have := Finset.sum_nonneg fun α (_ : α ∈ Finset.range D) => wt_nonneg α
    linarith
  have hst : ∀ α, integrated_slice_sum (grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved (count_active_slices (slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α) h η n)) h η) h β₀ n =
      grid_function_type.wt (grid_function_type.exists_J_prime_halved (count_active_slices (slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α) h η n)) η n 0 (ceil_beta_over_eta β₀ η) := fun α =>
    eval_reduction_to_weighted_exponential_sum _ hh hη hβ n fun j k' kernel_nonzero_2 => by
      refine (weight_element_slicing.sliced_function_satisfies_property f h_ball_bound_2 hβ₀ hh hη hr hk β i hD generic_point_support n main_result_q_submodule_and_formal_series α).2 k' fun h0 => kernel_nonzero_2 ?_
      simp [grid_function_type.exists_J_prime_halved, h0]
  simp only [← hst]
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioc h (h * Real.exp β₀))) := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ g : ℝ → ℝ≥0, Measurable g → (∀ μ, (g μ : ℝ) ≤ 1) →
      Integrable (fun μ => (g μ : ℝ) / h) (volume.restrict (Set.Ioc h (h * Real.exp β₀))) := by
    intro g hg hg1
    refine Integrable.mono' (integrable_const (1 / h)) ((measurable_coe_nnreal_real.comp hg).div_const h).aestronglyMeasurable
      (Filter.Eventually.of_forall fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (NNReal.coe_nonneg _) hh.le)]
    exact div_le_div_of_nonneg_right (hg1 μ) hh.le
  have hia : ∀ α j, Integrable (fun μ => ((slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α) j μ : ℝ) / h) (volume.restrict (Set.Ioc h (h * Real.exp β₀))) := fun α j =>
    homogeneous_poly_eval_bound_galois_valuation_analytic_structure _ (measurable_slice (h := h) (η := η) f β i D (64 * k) α j) (slice_le_one _ _ _ α j)
  have hib : ∀ α j, Integrable (fun μ => (grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved (count_active_slices (slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) / h)
      (volume.restrict (Set.Ioc h (h * Real.exp β₀))) := fun α j =>
    homogeneous_poly_eval_bound_galois_valuation_analytic_structure _ (measurable_sieve_cone_convolution_main_constructions _ h η j) (bounded_by_one_sieve_cone_convolution_main_constructions _ h η j)
  have hvol : volume.real (Set.Ioc h (h * Real.exp β₀)) = h * Real.exp β₀ - h :=
    Real.volume_real_Ioc_of_le (le_mul_of_one_le_right hh.le (Real.one_le_exp hβ.le))
  have h_j_eq_comp : ∀ j, j < n → ∫ μ in Set.Ioc h (h * Real.exp β₀), (∑ α ∈ Finset.range D, ((slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α) j μ : ℝ) / h) ≤
      (∫ μ in Set.Ioc h (h * Real.exp β₀), (∑ α ∈ Finset.range D, (grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved (count_active_slices (slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) / h)) +
        (if j < k then 1 else 0) * (2 * (Real.exp β₀ - 1)) := by
    intro j hjn
    have hc : Integrable (fun _ : ℝ => (if j < k then (1 : ℝ) else 0) * 2 / h) (volume.restrict (Set.Ioc h (h * Real.exp β₀))) :=
      integrable_const _
    calc ∫ μ in Set.Ioc h (h * Real.exp β₀), (∑ α ∈ Finset.range D, ((slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α) j μ : ℝ) / h)
        ≤ ∫ μ in Set.Ioc h (h * Real.exp β₀), ((∑ α ∈ Finset.range D,
            (grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved (count_active_slices (slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) / h) + (if j < k then (1 : ℝ) else 0) * 2 / h) := by
          refine integral_mono (integrable_finset_sum _ fun α _ => hia α j)
            ((integrable_finset_sum _ fun α _ => hib α j).add hc) fun μ => ?_
          have existence_special_eigenvector := weight_element_slicing.sum_beta_bound f h_ball_bound_2 hβ₀ hh hη hr hk β i hD generic_point_support n main_result_q_submodule_and_formal_series hjn μ
          have hind : 2 * (if j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀) then (1 : ℝ) else 0) ≤ (if j < k then (1 : ℝ) else 0) * 2 := by
            by_cases h1 : j < k
            · by_cases h2 : μ ∈ Set.Ioc h (h * Real.exp β₀) <;> simp [h1, h2]
            · simp [h1]
          simp only [← Finset.sum_div]
          rw [← add_div]
          exact div_le_div_of_nonneg_right (by linarith) hh.le
      _ = (∫ μ in Set.Ioc h (h * Real.exp β₀), (∑ α ∈ Finset.range D,
            (grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved (count_active_slices (slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) / h)) +
            (if j < k then 1 else 0) * (2 * (Real.exp β₀ - 1)) := by
          rw [integral_add (integrable_finset_sum _ fun α _ => hib α j) hc, setIntegral_const, hvol, smul_eq_mul]
          rw [exp_interval_algebraic_identity hh]
  have h_ratio_bound_6 : Real.exp β₀ ≤ 3 := by
    have := Real.exp_one_lt_d9
    have h1 : Real.exp β₀ ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
    linarith
  have he1 : 1 ≤ Real.exp β₀ := Real.one_le_exp hβ.le
  calc ∑ α ∈ Finset.range D, integrated_slice_sum (slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α) h β₀ n
      = ∑ j ∈ Finset.range n, ∫ μ in Set.Ioc h (h * Real.exp β₀), (∑ α ∈ Finset.range D, ((slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α) j μ : ℝ) / h) := by
        simp only [integrated_slice_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_finset_sum _ fun α _ => hia α j]
    _ ≤ ∑ j ∈ Finset.range n, ((∫ μ in Set.Ioc h (h * Real.exp β₀), (∑ α ∈ Finset.range D,
          (grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved (count_active_slices (slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) / h)) +
          (if j < k then 1 else 0) * (2 * (Real.exp β₀ - 1))) :=
        Finset.sum_le_sum fun j hj => h_j_eq_comp j (Finset.mem_range.1 hj)
    _ = ∑ α ∈ Finset.range D, integrated_slice_sum (grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved (count_active_slices (slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α) h η n)) h η) h β₀ n +
          ((Finset.range n).filter (· < k)).card * (2 * (Real.exp β₀ - 1)) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_boole]
        congr 1
        simp only [integrated_slice_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_finset_sum _ fun α _ => hib α j]
    _ ≤ ∑ α ∈ Finset.range D, integrated_slice_sum (grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved (count_active_slices (slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α) h η n)) h η) h β₀ n + 4 * k := by
        have hcard : (((Finset.range n).filter (· < k)).card : ℝ) ≤ k := by
          exact_mod_cast (Finset.card_le_card (t := Finset.range k) fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; exact hj.2).trans (Finset.card_range k).le
        have hc0 : (0 : ℝ) ≤ 2 * (Real.exp β₀ - 1) := by linarith
        have : (((Finset.range n).filter (· < k)).card : ℝ) * (2 * (Real.exp β₀ - 1)) ≤ k * 4 :=
          mul_le_mul hcard (by linarith) hc0 transition_matrix_existence
        linarith

end data_structure_indexed_norm_entropy_fiber

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds
