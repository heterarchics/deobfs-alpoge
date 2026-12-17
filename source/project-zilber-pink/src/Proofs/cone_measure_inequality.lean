module
public import Proofs.cone_volume_lower_bounds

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
  {E₁ E₂ : saturation_set → ZMod (p ^ n)}

omit [Fact p.Prime] in
theorem inf_le_of_uniform_bound {U : Set ℝ} {f : ℝ → ℝ≥0} {t : ℝ} (ht : 0 ≤ t) (h : ∀ μ ∈ U, (f μ : ℝ) ≤ t) :
    ((⨅ μ : U, f μ : ℝ≥0) : ℝ) ≤ t := by
  rcases isEmpty_or_nonempty U with hU | ⟨⟨μ, hμ⟩⟩
  · rw [NNReal.iInf_empty]
    simpa using ht
  · exact (NNReal.coe_le_coe.2 (ciInf_le (OrderBot.bddBelow _) (⟨μ, hμ⟩ : U))).trans (h μ hμ)

omit [Fact p.Prime] in
theorem inf_le_each_member {U : Set ℝ} {f : ℝ → ℝ≥0} {μ : ℝ} (hμ : μ ∈ U) : (⨅ μ : U, f μ : ℝ≥0) ≤ f μ :=
  ciInf_le (OrderBot.bddBelow _) (⟨μ, hμ⟩ : U)

theorem measure_is_finite_cone_partition_and_integral_bounds : IsFiniteMeasure (inverse_measure_on_Ico p) := by
  constructor
  unfold inverse_measure_on_Ico
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc ∫⁻ a in Set.Ico 1 (p : ℝ), ENNReal.ofReal a⁻¹ ≤ ∫⁻ _ in Set.Ico 1 (p : ℝ), 1 :=
        setLIntegral_mono' measurableSet_Ico fun a ha =>
          ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ ha.1)
    _ = volume (Set.Ico 1 (p : ℝ)) := setLIntegral_one _
    _ < ⊤ := by simp [Real.volume_Ico]

theorem bounded_measurable_integrable_cone {f : ℝ → ℝ} (hf : Measurable f) (B : ℝ) (hB : ∀ μ, |f μ| ≤ B) :
    Integrable f (inverse_measure_on_Ico p) :=
  haveI := measure_is_finite_cone_partition_and_integral_bounds (p := p)
  (integrable_const B).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun μ => by rw [Real.norm_eq_abs]; exact hB μ)

theorem measure_ratio_bound_on_interval {U : Set ℝ} (hU : MeasurableSet U) {lo δ' : ℝ} (hlo : 0 < lo) (h_delta_prime_bound : 0 ≤ δ')
    (h_ideal_factor : U ⊆ Set.Icc lo ((1 + δ') * lo)) {r : ℝ} (hr : 0 ≤ r) :
    r * integral_single p (indicator_nnreal_module_map_teichmuller U) * (1 - δ') ≤ r / ((1 + δ') * lo) * inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U) ∧
      r / ((1 + δ') * lo) * inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U) ≤ r * integral_single p (indicator_nnreal_module_map_teichmuller U) := by
  have hhi : 0 < (1 + δ') * lo := by positivity
  have hg : Measurable fun μ => (indicator_nnreal_module_map_teichmuller U μ : ℝ) := (measurable_real_toNNReal.indicator hU).coe_nnreal_real
  have hb : ∀ μ, (indicator_nnreal_module_map_teichmuller U μ : ℝ) ≤ (1 + δ') * lo := by
    intro μ
    by_cases hμ : μ ∈ U
    · simp only [indicator_nnreal_module_map_teichmuller, Set.indicator_of_mem hμ]
      rw [Real.coe_toNNReal _ (by linarith [(h_ideal_factor hμ).1])]
      exact (h_ideal_factor hμ).2
    · simp only [indicator_nnreal_module_map_teichmuller, Set.indicator_of_notMem hμ, NNReal.coe_zero]
      exact hhi.le
  have hI1 : Integrable (fun μ => (indicator_nnreal_module_map_teichmuller U μ : ℝ)) (inverse_measure_on_Ico p) :=
    bounded_measurable_integrable_cone hg _ fun μ => by rw [abs_of_nonneg (NNReal.coe_nonneg _)]; exact hb μ
  have hI2 : Integrable (fun μ => (indicator_nnreal_module_map_teichmuller U μ : ℝ) * indicator_nnreal_module_map_teichmuller U μ) (inverse_measure_on_Ico p) :=
    bounded_measurable_integrable_cone (hg.mul hg) (((1 + δ') * lo) * ((1 + δ') * lo)) fun μ => by
      rw [abs_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))]
      exact mul_le_mul (hb μ) (hb μ) (NNReal.coe_nonneg _) hhi.le
  have e1 : r * integral_single p (indicator_nnreal_module_map_teichmuller U) * (1 - δ') = ∫ μ, r * (indicator_nnreal_module_map_teichmuller U μ : ℝ) * (1 - δ') ∂inverse_measure_on_Ico p := by
    rw [integral_mul_const, integral_const_mul]
    rfl
  have e2 : r / ((1 + δ') * lo) * inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U) =
      ∫ μ, r / ((1 + δ') * lo) * ((indicator_nnreal_module_map_teichmuller U μ : ℝ) * indicator_nnreal_module_map_teichmuller U μ) ∂inverse_measure_on_Ico p := by
    rw [integral_const_mul]
    rfl
  have g_inverse_lipschitz : r * integral_single p (indicator_nnreal_module_map_teichmuller U) = ∫ μ, r * (indicator_nnreal_module_map_teichmuller U μ : ℝ) ∂inverse_measure_on_Ico p := by
    rw [integral_const_mul]
    rfl
  rw [e1, e2, g_inverse_lipschitz]
  constructor
  · refine integral_mono ((hI1.const_mul r).mul_const _) (hI2.const_mul _) fun μ => ?_
    by_cases hμ : μ ∈ U
    · simp only [indicator_nnreal_module_map_teichmuller, Set.indicator_of_mem hμ]
      have h_scaled_height_bound := (h_ideal_factor hμ).1
      rw [Real.coe_toNNReal _ (by linarith)]
      have h1 : (1 - δ') * ((1 + δ') * lo) ≤ μ := by nlinarith [mul_nonneg (mul_self_nonneg δ') hlo.le]
      rw [div_mul_eq_mul_div, le_div_iff₀ hhi]
      nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hr (by linarith : (0 : ℝ) ≤ μ))]
    · simp [indicator_nnreal_module_map_teichmuller, Set.indicator_of_notMem hμ]
  · refine integral_mono (hI2.const_mul _) (hI1.const_mul r) fun μ => ?_
    by_cases hμ : μ ∈ U
    · simp only [indicator_nnreal_module_map_teichmuller, Set.indicator_of_mem hμ]
      have h_scaled_height_bound := (h_ideal_factor hμ).1
      have mu_second := (h_ideal_factor hμ).2
      rw [Real.coe_toNNReal _ (by linarith)]
      rw [div_mul_eq_mul_div, div_le_iff₀ hhi]
      nlinarith [mul_le_mul_of_nonneg_left mu_second (mul_nonneg hr (by linarith : (0 : ℝ) ≤ μ))]
    · simp [indicator_nnreal_module_map_teichmuller, Set.indicator_of_notMem hμ]

theorem cone_sup_lower_bound (hW : prime_interval_and_condition_prop) {N' : Finset (OnePoint (ZMod p))} (hk : 3 ≤ N'.card)
    (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ support_interval p) {lo δ' : ℝ} (hlo : 0 < lo)
    (h_delta_prime_bound : 0 ≤ δ') (h_ideal_factor : U ⊆ Set.Icc lo ((1 + δ') * lo)) {m : ℕ} (hm : m < n) {v : OnePoint (ZMod p)}
    (boolean_component_weight : v ∉ N') {L L' : saturation_set → ZMod (p ^ n)} (hF : cone_relation E₁ E₂ v L L') {a c : ℕ → ℝ → ℝ≥0}
    (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) {h_main_result_11 : ℝ → ℝ≥0} (h_rho_pow_pos : ∀ μ ∈ U, (h_main_result_11 μ : ℝ) ≤ μ)
    (h_rho_lower_bound : ∀ μ ∈ U, c m μ + h_main_result_11 μ ≤ a m μ)
    (formally_smooth_2 : (∃ t : ℝ≥0, ∀ μ ∈ support_interval p, h_main_result_11 μ ≤ t ∧ t ≤ a (n - 1) μ) ∨
      ∀ i, ∀ μ ∈ support_interval p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) :
    inner_product_of_Z_up p n (a + c) (truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) + inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (c m)) (indicator_nnreal_module_map_teichmuller U) +
        ((⨅ μ : U, h_main_result_11 μ : ℝ≥0) : ℝ) * integral_single p (indicator_nnreal_module_map_teichmuller U) *
          (1 - (2 * n + 2) * (N'.card : ℝ)⁻¹ - (2 * n + 3) * δ') ≤
      martingale_type_via_monotone_linear_growth.derivation_image (proportional_entries_from (K := positive_valuation_set p) p v) (mollifier_function_construction S n a L ⊞₂ mollifier_function_construction S n c L') (cone_normalized_average S n N' U m E₁ E₂) := by
  set r : ℝ≥0 := ⨅ μ : U, h_main_result_11 μ with h_r_def
  set hi : ℝ := (1 + δ') * lo with hi_def_2
  have hhi : 0 < hi := by positivity
  have h_bound_66 : lo ≤ hi := by nlinarith
  have h_r_le_hi : (r : ℝ) ≤ hi := inf_le_of_uniform_bound hhi.le fun μ hμ => (h_rho_pow_pos μ hμ).trans (h_ideal_factor hμ).2
  have hℓ : 0 ≤ integral_single p (indicator_nnreal_module_map_teichmuller U) := integral_nonneg fun μ => NNReal.coe_nonneg _
  have h_nonneg_minkowski : 0 ≤ (r : ℝ) * integral_single p (indicator_nnreal_module_map_teichmuller U) := mul_nonneg r.coe_nonneg hℓ
  have hn : (m : ℝ) + 1 ≤ n := by exact_mod_cast hm
  have hε : 0 ≤ (N'.card : ℝ)⁻¹ := by positivity
  rcases formally_smooth_2 with ⟨t, ht⟩ | hint
  · have hra : ∀ μ ∈ support_interval p, r ≤ a (n - 1) μ := by
      intro μ hμ
      refine le_trans ?_ (ht μ hμ).2
      have h := inf_le_of_uniform_bound (U := U) (f := h_main_result_11) t.coe_nonneg fun μ' hμ' =>
        NNReal.coe_le_coe.2 (ht μ' (hUI hμ')).1
      exact_mod_cast h
    have h_basis_ext : ∀ μ ∈ U, c m μ + r ≤ a m μ := fun μ hμ =>
      (add_le_add le_rfl (inf_le_each_member (f := h_main_result_11) hμ)).trans (h_rho_lower_bound μ hμ)
    refine le_trans ?_ (cone_lower_bound_with_r S hW hU hUI hlo h_ideal_factor hm hk hE boolean_component_weight hF ha hc h_r_le_hi hra h_basis_ext)
    have h1 : 0 ≤ 1 - lo / hi := by
      rw [sub_nonneg, div_le_one hhi]
      exact h_bound_66
    have h2 : 1 - lo / hi ≤ δ' := by
      rw [sub_le_comm, le_div_iff₀ hhi]
      nlinarith [mul_nonneg (mul_self_nonneg δ') hlo.le]
    have key : 1 - (2 * n + 2) * (N'.card : ℝ)⁻¹ - (2 * n + 3) * δ' ≤
        1 - 3 * (N'.card : ℝ)⁻¹ - (2 * m + 1) * (1 - lo / hi) := by
      nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * m + 1),
        mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * n + 3 - (2 * m + 1)) h_delta_prime_bound,
        mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * n + 2 - 3) hε]
    nlinarith [mul_le_mul_of_nonneg_left key h_nonneg_minkowski]
  · set θ : ℝ≥0 := r / hi.toNNReal with theta_def_2
    have h_continuous_theta : (θ : ℝ) = r / hi := by
      rw [theta_def_2, NNReal.coe_div, Real.coe_toNNReal _ hhi.le]
    have hθ : θ ≤ 1 := by
      rw [← NNReal.coe_le_coe, h_continuous_theta, NNReal.coe_one, div_le_one hhi]
      exact h_r_le_hi
    have norm_bound_hypothesis : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ := by
      intro μ hμ
      have h_scaled_height_bound := (h_ideal_factor hμ).1
      have mu_second := (h_ideal_factor hμ).2
      have h1 : θ * μ.toNNReal ≤ r := by
        rw [← NNReal.coe_le_coe, NNReal.coe_mul, h_continuous_theta, Real.coe_toNNReal _ (by linarith)]
        rw [div_mul_eq_mul_div, div_le_iff₀ hhi]
        exact mul_le_mul_of_nonneg_left mu_second r.coe_nonneg
      exact h1.trans ((inf_le_each_member hμ).trans (le_tsub_of_add_le_left (h_rho_lower_bound μ hμ)))
    refine le_trans ?_ (cone_lower_bound_with_theta S hW hU hUI hlo h_ideal_factor hm hk hE boolean_component_weight hF ha hc hint hθ norm_bound_hypothesis)
    obtain ⟨hX1, hX2⟩ := measure_ratio_bound_on_interval (p := p) hU hlo h_delta_prime_bound h_ideal_factor r.coe_nonneg
    rw [← hi_def_2, ← h_continuous_theta] at hX1 hX2
    set F : ℝ := 1 - (2 * n + 2) * (N'.card : ℝ)⁻¹ with h_squared_norm_bound
    have spectrum_map_composition : F ≤ 1 := by nlinarith
    have hd : 0 ≤ (r : ℝ) * integral_single p (indicator_nnreal_module_map_teichmuller U) * ((2 * n + 3) * δ') := mul_nonneg h_nonneg_minkowski (by positivity)
    have e : (r : ℝ) * integral_single p (indicator_nnreal_module_map_teichmuller U) * (F - (2 * n + 3) * δ') =
        (r : ℝ) * integral_single p (indicator_nnreal_module_map_teichmuller U) * F - (r : ℝ) * integral_single p (indicator_nnreal_module_map_teichmuller U) * ((2 * n + 3) * δ') := by ring
    rw [e]
    by_cases hF0 : 0 ≤ F
    · have h3 := mul_le_mul_of_nonneg_right hX1 hF0
      have h4 : (r : ℝ) * integral_single p (indicator_nnreal_module_map_teichmuller U) * δ' * F ≤ (r : ℝ) * integral_single p (indicator_nnreal_module_map_teichmuller U) * δ' :=
        mul_le_of_le_one_right (mul_nonneg h_nonneg_minkowski h_delta_prime_bound) spectrum_map_composition
      have h5 : (r : ℝ) * integral_single p (indicator_nnreal_module_map_teichmuller U) * δ' ≤ (r : ℝ) * integral_single p (indicator_nnreal_module_map_teichmuller U) * ((2 * n + 3) * δ') :=
        mul_le_mul_of_nonneg_left (by nlinarith) h_nonneg_minkowski
      nlinarith
    · have h3 := mul_le_mul_of_nonpos_right hX2 (le_of_lt (not_le.1 hF0))
      nlinarith

end additive_combinatorics_sieve.Cone.cone_partition_and_integral_bounds
